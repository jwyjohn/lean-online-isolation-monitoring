module

public import IsolationMonitoring.Monitoring.Optimal.Basic
public import IsolationMonitoring.Monitoring.Optimal.Size
public import IsolationMonitoring.Monitoring.Staleness.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic

/-!
# A search over the writers for SI and SER

The state has four relations on versions and one relation from sessions to versions.
The step takes unions. A transaction contributes a pair only once, regardless of the
number of times it reads a version. The verdict searches for ranks of versions.
Versions have equal ranks exactly when one transaction wrote them.

For a read of `x`, each preceding session operation and each read in the transaction
puts a lower bound on its snapshot. At SI each earlier writer of a key that the
transaction writes also gives a lower bound. At SER the snapshot must include each
writer before the transaction. The check uses the same tables at every depth.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind

/-- A version consists of its key and its value. -/
abbrev Version := ℕ × ℕ

/-- The five tables after a prefix. The pairs in the last four tables refer to versions. -/
structure State where
  /-- Versions read or written by a session. -/
  seen : Finset (ℕ × Version)
  /-- Versions written in one transaction, including the diagonal. -/
  same : Finset (Version × Version)
  /-- A version required before a write and that write. -/
  prior : Finset (Version × Version)
  /-- A version required in a snapshot and a version read from that snapshot. -/
  observed : Finset (Version × Version)
  /-- A version read and a version written in the same transaction. -/
  update : Finset (Version × Version)
deriving DecidableEq

namespace State

/-- All tables start empty. -/
def empty : State := ⟨∅, ∅, ∅, ∅, ∅⟩

/-- The versions that session `s` has read or written. -/
def past (σ : State) (s : ℕ) : Finset Version :=
  (σ.seen.filter fun p => p.1 = s).image Prod.snd

/-- Add the pairs of an arrival. Include the old session and all external reads
of the arrival in the lower bounds on its snapshot. -/
def step (σ : State) (a : Arrival ℕ ℕ) : State :=
  let R := a.txn.extReads.toFinset
  let W := a.txn.writes
  let P := σ.past a.sid ∪ R
  ⟨σ.seen ∪ ({a.sid} ×ˢ (R ∪ W)), σ.same ∪ (W ×ˢ W), σ.prior ∪ (P ×ˢ W),
    σ.observed ∪ (P ×ˢ R), σ.update ∪ (R ×ˢ W)⟩

/-- The set of written versions. -/
def domain (σ : State) : Finset Version := σ.same.image Prod.fst

/-- The test of a possible writer order. Use SER for `I = .ser` and SI otherwise.
The first two conditions test writer identity and strict precedence. The last two
require that no other writer of the read key in the snapshot follows its source. -/
def Valid (σ : State) (I : Level) (f : Version → ℕ) : Prop :=
  (∀ x ∈ σ.domain, ∀ y ∈ σ.domain, f x = f y ↔ (x,y) ∈ σ.same) ∧
  (∀ p ∈ σ.prior, f p.1 < f p.2) ∧
  (∀ p ∈ σ.observed, ∀ z ∈ σ.domain, z.1 = p.2.1 → f z ≤ f p.1 → f z ≤ f p.2) ∧
  (∀ p ∈ σ.update, ∀ z ∈ σ.domain, z.1 = p.1.1 →
    (if I = .ser then f z < f p.2
     else ∃ y ∈ σ.domain, y.1 = p.2.1 ∧ f z ≤ f y ∧ f y < f p.2) → f z ≤ f p.1)

/-- Decide the four finite tests of `Valid`. -/
instance (σ : State) (I : Level) (f : Version → ℕ) : Decidable (σ.Valid I f) := by
  unfold Valid
  infer_instance

/-- Try all ranks below `n` on the listed versions. Keep `f` elsewhere.
At the end of the list, run the four tests of `Valid`. -/
def search (σ : State) (I : Level) (n : ℕ) (f : Version → ℕ) : List Version → Bool
  | [] => decide (σ.Valid I f)
  | x :: xs => (List.range n).any fun j => search σ I n (Function.update f x j) xs

/-- List the domain in lexicographic order. -/
def entries (σ : State) : List Version :=
  ((σ.domain.map toLex.toEmbedding).sort (· ≤ ·)).map ofLex

/-- Give each version a rank below the number of versions and test for a valid assignment.
Use SER for `I = .ser` and SI otherwise. -/
def accepts (σ : State) (I : Level) : Bool :=
  σ.search I σ.domain.card (fun _ => 0) σ.entries

private theorem search_sound {σ : State} {I : Level} {n : ℕ} {f : Version → ℕ}
    {xs : List Version} (h : σ.search I n f xs = true) :
    ∃ g, σ.Valid I g ∧ (∀ x ∈ xs, g x < n) ∧ ∀ x ∉ xs, g x = f x := by
  induction xs generalizing f with
  | nil => exact ⟨f, of_decide_eq_true h, by simp, fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨j,hm,hj⟩ := List.any_eq_true.mp h
    obtain ⟨g,hg,hb,he⟩ := ih hj
    refine ⟨g,hg,?_,?_⟩
    · intro y hy
      by_cases ht : y ∈ xs
      · exact hb y ht
      have eq := (List.mem_cons.mp hy).resolve_right ht
      rw [he y ht,eq,Function.update_self]
      exact List.mem_range.mp hm
    · intro y hy
      simp only [List.mem_cons,not_or] at hy
      rw [he y hy.2,Function.update_of_ne hy.1]

private theorem search_complete {σ : State} {I : Level} {n : ℕ} {f g : Version → ℕ}
    {xs : List Version} (h : σ.Valid I g) (hb : ∀ x ∈ xs, g x < n)
    (he : ∀ x ∉ xs, f x = g x) : σ.search I n f xs = true := by
  induction xs generalizing f with
  | nil =>
    have : f = g := funext fun x => he x List.not_mem_nil
    exact decide_eq_true (this.symm ▸ h)
  | cons x xs ih =>
    rw [search, List.any_eq_true]
    refine ⟨g x, List.mem_range.mpr (hb _ List.mem_cons_self),
      ih (fun y hy => hb y (List.mem_cons_of_mem _ hy)) ?_⟩
    intro y hy
    by_cases hxy : y = x
    · simp [hxy]
    · rw [Function.update_of_ne hxy, he y (by simp [hxy,hy])]

/-- Acceptance gives valid ranks below the domain size on the domain and zero elsewhere. -/
theorem bounded_of_accepts {σ : State} {I : Level} (h : σ.accepts I = true) :
    ∃ g, σ.Valid I g ∧ (∀ x ∈ σ.domain, g x < σ.domain.card) ∧
      ∀ x ∉ σ.domain, g x = 0 := by
  obtain ⟨g,hg,hb,he⟩ := search_sound h
  exact ⟨g,hg,fun x hx => hb x (by simpa [entries] using hx),
    fun x hx => he x (by simpa [entries] using hx)⟩

/-- Acceptance gives a valid assignment of ranks. -/
theorem valid_of_accepts {σ : State} {I : Level} (h : σ.accepts I = true) :
    ∃ f, σ.Valid I f := by
  obtain ⟨g,hg,_⟩ := bounded_of_accepts h
  exact ⟨g,hg⟩

/-- A valid assignment with ranks below the size of the domain on that domain
and zero outside it gives acceptance. -/
theorem accepts_of_valid {σ : State} {I : Level} {f : Version → ℕ} (h : σ.Valid I f)
    (hb : ∀ x ∈ σ.domain, f x < σ.domain.card) (hz : ∀ x ∉ σ.domain, f x = 0) :
    σ.accepts I = true := by
  have he (x : Version) : x ∈ σ.entries ↔ x ∈ σ.domain := by
    simp [entries]
  exact search_complete h (fun x hx => hb x ((he x).mp hx))
    (fun x hx => (hz x (mt (he x).mpr hx)).symm)

end State

/-- The online checker for SER when `I = .ser` and SI otherwise.
Its step and verdict are independent of the staleness bound. -/
def checker (I : Level) : OnlineChecker ℕ ℕ where
  State := State
  init := State.empty
  step := State.step
  verdict σ := σ.accepts I

/-- Equality of the five finite tables decides equality of checker states. -/
instance (I : Level) : DecidableEq (checker I).State := inferInstanceAs (DecidableEq State)

end IsolationMonitoring.Optimal.Blind
