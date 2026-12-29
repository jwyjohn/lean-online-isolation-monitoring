module

public import IsolationMonitoring.Checker.Online
public import Mathlib.Data.Finset.Prod

/-!
# A port checker for Serializability

The checker uses the promise `resolvedUpdate`, which includes `noBlindOverwrite`.
With blind overwrites, the checker can accept an input that violates SER.

The ports are the endpoints of possible edges to and from the next arrival.
The target for version `x` is the child of its writer. Thus an external read of `x`
selects the row for its outgoing edge directly. A missing child gives an empty row.
`Src` gives the sources of incoming edges.

`Core` stores three finite sets. The queries `known`, `closed` and `reach` test membership.
On accepted inputs in `resolvedUpdate`, `Core.reach x (.ver y)` gives the strict order
of versions of one key.
The other columns record paths to sessions and to the writers and readers of current versions.
`Core.step` tests for a fork and for a cycle through the arrival.
`Core.add` adds the product of the rows and columns that the arrival connects.
`serChecker` keeps the state `none` after a violation.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER

/-- A key and the value of a last write of that key. -/
abbrev Version := ℕ × ℕ

/-- A session, a writer, or the writer and readers of a current version. -/
inductive Src where
  | sess (s : ℕ)
  | ver (x : Version)
  | rg (x : Version)
deriving DecidableEq, Repr

/-- A state without a violation. A path can have length zero. -/
structure Core where
  /-- The versions with writers. -/
  versions : Finset Version
  /-- The versions with children. -/
  parents : Finset Version
  /-- Paths from children to sources. -/
  paths : Finset (Version × Src)
deriving DecidableEq

namespace Core

/-- Test whether the version has a writer. -/
def known (c : Core) (x : Version) : Bool := decide (x ∈ c.versions)

/-- Test whether the version has a child. -/
def closed (c : Core) (x : Version) : Bool := decide (x ∈ c.parents)

/-- Test whether the child of `t` reaches a transaction in source `q`. -/
def reach (c : Core) (t : Version) (q : Src) : Bool := decide ((t, q) ∈ c.paths)

/-- The answers to the three queries determine the state. -/
@[ext] theorem ext {c d : Core} (hk : c.known = d.known) (hc : c.closed = d.closed)
    (hr : c.reach = d.reach) : c = d := by
  have hv : c.versions = d.versions := Finset.ext fun x => by
    simpa only [known, decide_eq_true_eq] using Bool.eq_iff_iff.mp (congrFun hk x)
  have hp : c.parents = d.parents := Finset.ext fun x => by
    simpa only [closed, decide_eq_true_eq] using Bool.eq_iff_iff.mp (congrFun hc x)
  have he : c.paths = d.paths := by
    apply Finset.ext
    rintro ⟨t, q⟩
    simpa only [reach, decide_eq_true_eq] using Bool.eq_iff_iff.mp (congrFun (congrFun hr t) q)
  cases c
  cases d
  exact Core.mk.injEq .. |>.mpr ⟨hv, hp, he⟩

/-- The state for the empty input. -/
def empty : Core := ⟨∅, ∅, ∅⟩

/-- The arrival is a new child for version `x`. -/
def child (c : Core) (a : Arrival ℕ ℕ) (x : Version) : Bool :=
  c.known x && decide (x ∈ a.txn.extReads) && decide (a.txn.Writes x.1)

/-- An external read returns a version with a child and the arrival writes the same key. -/
def fork (c : Core) (a : Arrival ℕ ℕ) : Bool :=
  a.txn.extReads.any fun x => c.closed x && decide (a.txn.Writes x.1)

/-- An old target reaches an incoming edge of the arrival. -/
def intoNew (c : Core) (a : Arrival ℕ ℕ) (t : Version) : Bool :=
  c.reach t (.sess a.sid) || a.txn.extReads.any fun x =>
    c.reach t (.ver x) || (decide (a.txn.Writes x.1) && c.reach t (.rg x))

/-- An outgoing edge of the arrival leads to an old source. -/
def fromNew (c : Core) (a : Arrival ℕ ℕ) (q : Src) : Bool :=
  a.txn.extReads.any fun t => c.reach t q

/-- An outgoing edge leads back to an incoming edge. -/
def cycle (c : Core) (a : Arrival ℕ ℕ) : Bool :=
  a.txn.extReads.any (c.intoNew a)

/-- A group ceases to be a source when the version gets a child. -/
def keep (c : Core) (a : Arrival ℕ ℕ) : Src → Bool
  | .rg x => !(c.closed x || c.child a x)
  | _ => true

/-- The arrival belongs to this source if the source stays active. -/
def joins (c : Core) (a : Arrival ℕ ℕ) : Src → Bool
  | .sess s => decide (a.sid = s)
  | .ver x => decide (a.txn.lastWrite x.1 = some x.2)
  | .rg x => decide (a.txn.lastWrite x.1 = some x.2) ||
      (c.known x && decide (x ∈ a.txn.extReads))

/-- The last write of each key in the transaction. -/
def lastWrites (t : Txn ℕ ℕ) : Finset Version :=
  (t.writeKeys.dedup.filterMap fun k => (t.lastWrite k).map (k, ·)).toFinset

/-- Versions for which the arrival is a child. -/
def updates (c : Core) (a : Arrival ℕ ℕ) : Finset Version :=
  a.txn.extReads.toFinset.filter fun x => c.known x ∧ a.txn.Writes x.1

/-- Rows with a path to an incoming edge of the arrival. -/
def rows (c : Core) (a : Arrival ℕ ℕ) : Finset Version :=
  let reads := a.txn.extReads.toFinset
  let groups := (reads.filter fun x => a.txn.Writes x.1).image Src.rg
  let incoming := insert (.sess a.sid) (reads.image Src.ver ∪ groups)
  (c.paths.filter fun p => p.2 ∈ incoming).image Prod.fst

/-- Columns that an outgoing edge of the arrival can reach. -/
def columns (c : Core) (a : Arrival ℕ ℕ) : Finset Src :=
  let reads := a.txn.extReads.toFinset
  (c.paths.filter fun p => p.1 ∈ reads).image Prod.snd

/-- Sources that contain the arrival if they stay active. -/
def sources (c : Core) (a : Arrival ℕ ℕ) : Finset Src :=
  let writes := lastWrites a.txn
  let reads := a.txn.extReads.toFinset ∩ c.versions
  insert (.sess a.sid) (writes.image Src.ver ∪ (writes ∪ reads).image Src.rg)

/-- Add all paths from `xs` to `qs`. Test the two coordinates of each old path
to remove duplicates before the union. -/
def addPaths (c : Core) (xs : Finset Version) (qs : Finset Src) : Finset (Version × Src) :=
  let old := c.paths.filter fun p => ¬ (p.2 ∈ qs ∧ p.1 ∈ xs)
  old.disjUnion (xs ×ˢ qs) (Finset.disjoint_left.mpr fun _ ho hn =>
    (Finset.mem_filter.mp ho).2 (Finset.mem_product.mp hn).symm)

/-- Add the versions and paths through the arrival. Remove groups of versions with children. -/
def add (c : Core) (a : Arrival ℕ ℕ) : Core :=
  let us := c.updates a
  let paths := c.addPaths (us ∪ c.rows a) (c.sources a ∪ c.columns a)
  ⟨lastWrites a.txn ∪ c.versions, us ∪ c.parents, paths.filter fun p => c.keep a p.2⟩

/-- Reject a fork or a cycle. Otherwise add the arrival. -/
def step (c : Core) (a : Arrival ℕ ℕ) : Option Core :=
  if c.fork a || c.cycle a then none else some (c.add a)

variable {c : Core} {a : Arrival ℕ ℕ} {x : Version} {q : Src}

theorem mem_lastWrites {t : Txn ℕ ℕ} :
    x ∈ lastWrites t ↔ t.lastWrite x.1 = some x.2 := by
  constructor
  · intro hx
    obtain ⟨k, -, h⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hw
  · intro hw
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr
      ⟨x.1, List.mem_dedup.mpr (Txn.writes_of_lastWrite hw), by simp [hw]⟩)

theorem mem_updates : x ∈ c.updates a ↔ c.child a x = true := by
  simp [updates, child, and_assoc, and_left_comm]

theorem mem_rows : x ∈ c.rows a ↔ c.intoNew a x = true := by
  simp only [rows, Finset.mem_image, Finset.mem_filter, Finset.mem_insert, Finset.mem_union,
    List.mem_toFinset, intoNew, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    reach, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨t, p⟩, ⟨hp, h⟩, rfl⟩
    dsimp only at h
    rcases h with rfl | ⟨y, hy, rfl⟩ | ⟨y, ⟨hy, hw⟩, rfl⟩
    · exact .inl hp
    · exact .inr ⟨y, hy, .inl hp⟩
    · exact .inr ⟨y, hy, .inr ⟨hw, hp⟩⟩
  · rintro (hs | ⟨y, hy, hv | ⟨hw, hg⟩⟩)
    · exact ⟨(x, .sess a.sid), ⟨hs, .inl rfl⟩, rfl⟩
    · exact ⟨(x, .ver y), ⟨hv, .inr (.inl ⟨y, hy, rfl⟩)⟩, rfl⟩
    · exact ⟨(x, .rg y), ⟨hg, .inr (.inr ⟨y, ⟨hy, hw⟩, rfl⟩)⟩, rfl⟩

theorem mem_columns : q ∈ c.columns a ↔ c.fromNew a q = true := by
  simp [columns, Finset.mem_image, Prod.exists, fromNew, reach, and_comm]

theorem mem_sources : q ∈ c.sources a ↔ c.joins a q = true := by
  cases q <;> simp [sources, Finset.mem_image, mem_lastWrites, joins, known, and_comm]
  exact eq_comm

theorem mem_addPaths {xs : Finset Version} {qs : Finset Src} :
    (x, q) ∈ c.addPaths xs qs ↔ (x, q) ∈ c.paths ∨ x ∈ xs ∧ q ∈ qs := by
  simp only [addPaths, Finset.mem_disjUnion, Finset.mem_filter, Finset.mem_product]
  rw [show q ∈ qs ∧ x ∈ xs ↔ x ∈ xs ∧ q ∈ qs from and_comm]
  by_cases h : x ∈ xs ∧ q ∈ qs <;> simp [h]

/-- A version has a writer after the step exactly when it had one or the last write
of its key in the arrival gives this version. -/
theorem known_add : (c.add a).known x =
    (c.known x || decide (a.txn.lastWrite x.1 = some x.2)) := by
  rw [Bool.eq_iff_iff]
  simp only [add, known, decide_eq_true_eq, Finset.mem_union, mem_lastWrites, Bool.or_eq_true]
  exact or_comm

/-- A version has a child after the step exactly when it had one or the arrival is its child. -/
theorem closed_add : (c.add a).closed x = (c.closed x || c.child a x) := by
  rw [Bool.eq_iff_iff]
  simp only [add, closed, decide_eq_true_eq, Finset.mem_union, mem_updates, Bool.or_eq_true]
  exact or_comm

/-- A path to a source that stays active is old or goes through the arrival. -/
theorem reach_add : (c.add a).reach x q = (c.keep a q && (c.reach x q ||
    ((c.child a x || c.intoNew a x) && (c.joins a q || c.fromNew a q)))) := by
  rw [Bool.eq_iff_iff]
  simp only [reach, add, decide_eq_true_eq, Finset.mem_filter, Finset.mem_union,
    mem_addPaths, mem_updates, mem_rows, mem_sources, mem_columns,
    Bool.and_eq_true, Bool.or_eq_true]
  exact and_comm

end Core

/-- The online SER checker on `resolvedUpdate` and `noBlindOverwrite`. -/
def serChecker : OnlineChecker ℕ ℕ where
  State := Option Core
  init := some Core.empty
  step o a := o.bind fun c => c.step a
  verdict o := o.isSome

/-- Compare the three finite sets in accepted states. All violations have state `none`. -/
instance : DecidableEq serChecker.State := inferInstanceAs (DecidableEq (Option Core))

variable {l : List (Arrival ℕ ℕ)} {c : Core}

theorem run_concat_of_some (hr : serChecker.run l = some c) (a : Arrival ℕ ℕ) :
    serChecker.run (l ++ [a]) = c.step a := by
  rw [OnlineChecker.run_concat, hr]
  rfl

theorem run_concat_of_none (hr : serChecker.run l = none) (a : Arrival ℕ ℕ) :
    serChecker.run (l ++ [a]) = none := by
  rw [OnlineChecker.run_concat, hr]
  rfl

end IsolationMonitoring.Optimal.SER
