module

public import IsolationMonitoring.Monitoring.Optimal.SER.Checker

/-!
# A window checker for Serializability

The checker assumes no blind overwrite and arrival staleness at most `d`.
Each external read selects one of the last `d` versions of its key.

* `State` stores versions with their lags and paths between ports. Lag zero denotes the
  newest version. A row starts at the child of a version. A column ends at a session,
  a writer, or the writer and readers of a version without a child.
* `State.ports` gives the part of the SER port checker that the next arrival can inspect.
  On accepted inputs, the versions with children have positive lags.
* `State.next` increases the lags of the old versions of each written key. It adds each
  last write with lag zero and keeps only lags below `d`.
* `State.step` tests the arrival and adds paths before it removes expired ports.
  The remaining paths can pass through expired versions.
* `checker d` uses `none` for a violation. Both tables of an accepted state are finite sets.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

/-- The window entries and the paths between the retained ports. -/
structure State where
  /-- A version and its lag in the window of its key. -/
  slots : Finset (Version × ℕ)
  /-- Paths from children of retained versions to retained sources. -/
  paths : Finset (Version × Src)

/-- Compare the window entries and the paths of two states. -/
instance instDecidableEqState : DecidableEq State
  | ⟨s, p⟩, ⟨t, q⟩ =>
    decidable_of_iff (s = t ∧ p = q) (by simp only [State.mk.injEq])

/-- A session is always available. A writer or group needs a retained version. -/
def active (vs : Finset Version) : Src → Bool
  | .sess _ => true
  | .ver x | .rg x => decide (x ∈ vs)

namespace State

/-- The versions in the windows. -/
def live (σ : State) : Finset Version := σ.slots.image Prod.fst

/-- The port checker with the retained versions, parents and paths. -/
def ports (σ : State) : Core :=
  ⟨σ.live, (σ.slots.filter fun p => 0 < p.2).image Prod.fst, σ.paths⟩

/-- Increase the lag of an old version if the arrival writes its key. -/
def bump (a : Arrival ℕ ℕ) (p : Version × ℕ) : Version × ℕ :=
  (p.1, if a.txn.Writes p.1.1 then p.2 + 1 else p.2)

/-- Retain the last `d` versions of each key after the new writes. -/
def next (σ : State) (d : ℕ) (a : Arrival ℕ ℕ) : Finset (Version × ℕ) :=
  let news := a.txn.writes.image fun x => (x, 0)
  (news ∪ σ.slots.image (bump a)).filter fun p => p.2 < d

/-- Retain paths with both endpoints available in the new windows. -/
def trim (slots : Finset (Version × ℕ)) (c : Core) : State :=
  let vs := slots.image Prod.fst
  ⟨slots, c.paths.filter fun p => p.1 ∈ vs ∧ active vs p.2⟩

/-- Run the port test and path update. On success, restrict the result to the new windows. -/
def step (σ : State) (d : ℕ) (a : Arrival ℕ ℕ) : Option State :=
  (σ.ports.step a).map (trim (σ.next d a))

/-- A version is live exactly when the window stores it at some lag. -/
theorem mem_live {σ : State} {x : Version} : x ∈ σ.live ↔ ∃ i, (x, i) ∈ σ.slots := by
  simp [live, Finset.mem_image, Prod.exists]

/-- The port state marks a version as closed exactly when it has a positive lag. -/
theorem closed_iff {σ : State} {x : Version} :
    σ.ports.closed x = true ↔ ∃ i, (x, i) ∈ σ.slots ∧ 0 < i := by
  rw [Core.closed, decide_eq_true_eq]
  simp [ports, Finset.mem_image, Prod.exists]

/-- Each new window contains the last write and the old entries at their updated lags,
subject to the lag limit. -/
theorem mem_next {σ : State} {d i : ℕ} {a : Arrival ℕ ℕ} {x : Version} :
    (x, i) ∈ σ.next d a ↔ i < d ∧
      ((a.txn.lastWrite x.1 = some x.2 ∧ i = 0) ∨
        ∃ j, (x, j) ∈ σ.slots ∧ (if a.txn.Writes x.1 then j + 1 else j) = i) := by
  simp [next, bump, Finset.mem_image, Prod.exists, Txn.mem_writes, and_assoc,
    and_left_comm, and_comm, eq_comm]

end State

/-- The SER checker for inputs without a blind overwrite and with arrival staleness at most
`d`. The state `none` records a violation. -/
def checker (d : ℕ) : OnlineChecker ℕ ℕ where
  State := Option State
  init := some ⟨∅, ∅⟩
  step o a := o.bind fun σ => σ.step d a
  verdict o := o.isSome

/-- Compare the two finite sets, or the violation state. -/
instance (d : ℕ) : DecidableEq (checker d).State := inferInstanceAs (DecidableEq (Option State))

end IsolationMonitoring.Optimal.SER.Window
