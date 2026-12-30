module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowCorrect

/-!
# Remove key tags of sources in the last window position

Keep each source that has room for another write of its key.
`CanAdd B a x` requires the row of `x` to lack the tag for source `a` and key `x.1`.
Some row must have this tag and lack the conflict mark for `x`.

`Support.prune` accepts a binary test for support from a member of a set.
With `CanAdd`, `retained` computes the greatest set of live versions in which each
version has room or can gain a new path from a member of the set. `project` keeps the cells,
all conflict marks and the key tags of these sources. `project_idem` proves that a
second application gives the same state.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open ManyKeys

namespace Projection

/-- The cell stays in the window after one more write of its key. -/
def Room (d : ℕ) (C : Finset Cell) (x : Version) : Prop :=
  ∃ c ∈ C, c.1 = x ∧ c.2 + 1 < d

instance (d : ℕ) (C : Finset Cell) (x : Version) : Decidable (Room d C x) := by
  unfold Room
  infer_instance

/-- The row of `x` lacks the tag for `a` and key `x.1`.
Some row has that tag and no conflict mark for `x`. -/
def CanAdd (B : Table) (a x : Version) : Prop :=
  (.inr x, a, some x.1) ∉ B ∧
    ∃ p ∈ B, p.2 = (a, some x.1) ∧ (p.1, x, none) ∉ B

instance (B : Table) (a x : Version) : Decidable (CanAdd B a x) := by
  unfold CanAdd
  infer_instance

variable {d : ℕ} {C : Finset Cell} {B D : Table} {A U : Finset Version}
  {a x y : Version} {i : Index} {t : Option ℕ}

theorem canAdd_iff : CanAdd B a x ↔ (.inr x, a, some x.1) ∉ B ∧
    ∃ i, (i, a, some x.1) ∈ B ∧ (i, x, none) ∉ B := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨i, m⟩, hm, he, hn⟩
    exact ⟨i, (show m = (a, some x.1) from he) ▸ hm, hn⟩
  · rintro ⟨i, hm, hn⟩
    exact ⟨_, hm, rfl, hn⟩

namespace Support

variable (R : Version → Version → Prop)

/-- Each member has room or a member of the set supports it under `R`. -/
def Supported (d : ℕ) (C : Finset Cell) (U : Finset Version) : Prop :=
  ∀ x ∈ U, Room d C x ∨ ∃ a ∈ U, R a x

variable [DecidableRel R]

/-- Keep each member of `A` with room or with support from a member of `A` under `R`. -/
def pass (d : ℕ) (C : Finset Cell) (A : Finset Version) : Finset Version :=
  A.filter fun x => Room d C x ∨ ∃ a ∈ A, R a x

/-- Apply `pass` until the set is stable or the budget is zero. -/
def prune (d : ℕ) (C : Finset Cell) :
    ℕ → Finset Version → Finset Version
  | 0, A => A
  | n + 1, A =>
    let U := pass R d C A
    if U = A then A else prune d C n U

/-- With at least `A.card` passes available, `prune` gives the greatest supported subset of `A`. -/
theorem spec (n : ℕ) (hn : A.card ≤ n) :
    let V := prune R d C n A
    V ⊆ A ∧ Supported R d C V ∧ ∀ U ⊆ A, Supported R d C U → U ⊆ V := by
  induction n generalizing A with
  | zero =>
    have h : A = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [h, prune, Supported]
  | succ n ih =>
    have hs : pass R d C A ⊆ A := Finset.filter_subset _ _
    rw [prune]
    dsimp only
    split
    next he =>
      refine ⟨Finset.Subset.refl _, fun x hx => ?_, fun _ h _ => h⟩
      exact (Finset.mem_filter.mp (he.symm.subset hx)).2
    next he =>
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, he⟩)
      obtain ⟨h, h', hmax⟩ := ih (A := pass R d C A) (by omega)
      refine ⟨h.trans hs, h', fun U hu hp => hmax U (fun x hx => ?_) hp⟩
      refine Finset.mem_filter.mpr ⟨hu hx, (hp x hx).imp_right ?_⟩
      rintro ⟨b, hb, hc⟩
      exact ⟨b, hu hb, hc⟩

/-- The result contains each subset of `A` that supports all its members outside the result. -/
theorem closed (d : ℕ) (C : Finset Cell) (A : Finset Version) :
    let V := prune R d C A.card A
    ∀ U ⊆ A, (∀ x ∈ U, x ∈ V ∨ ∃ a ∈ U, R a x) → U ⊆ V := by
  intro V U hu hs
  obtain ⟨live, supported, maximal⟩ := spec R (d := d) (C := C) (A := A) _ le_rfl
  suffices U ∪ V ⊆ V from fun _ h => this (Finset.mem_union_left _ h)
  apply maximal _ (Finset.union_subset hu live)
  intro x hx
  have keep (h : x ∈ V) : Room d C x ∨ ∃ a ∈ U ∪ V, R a x :=
    (supported x h).imp_right fun ⟨b, hb, he⟩ => ⟨b, Finset.mem_union_right _ hb, he⟩
  rcases Finset.mem_union.mp hx with hx | hx
  · rcases hs x hx with hx | ⟨b, hb, he⟩
    · exact keep hx
    · exact .inr ⟨b, Finset.mem_union_left _ hb, he⟩
  · exact keep hx

end Support

/-- Keep the members of `A` with room or a possible incoming path from `A`. -/
def pass (d : ℕ) (C : Finset Cell) (B : Table) (A : Finset Version) : Finset Version :=
  Support.pass (CanAdd B) d C A

/-- Stop at a fixed point or after `n` passes. A budget of `A.card` passes suffices. -/
def prune (d : ℕ) (C : Finset Cell) (B : Table) : ℕ → Finset Version → Finset Version :=
  Support.prune (CanAdd B) d C

/-- The sources that remain after all deletions. -/
def retained (d : ℕ) (C : Finset Cell) (B : Table) :=
  let L := C.image Prod.fst
  prune d C B L.card L

/-- Each member has room or a possible incoming path from the same set. -/
def Supported (d : ℕ) (C : Finset Cell) (B : Table) (U : Finset Version) : Prop :=
  Support.Supported (CanAdd B) d C U

theorem live : retained d C B ⊆ C.image Prod.fst :=
  (Support.spec (CanAdd B) (d := d) (C := C) (A := C.image Prod.fst) _ le_rfl).1

theorem supported : Supported d C B (retained d C B) :=
  (Support.spec (CanAdd B) _ le_rfl).2.1

theorem maximal (hu : U ⊆ C.image Prod.fst) (hs : Supported d C B U) :
    U ⊆ retained d C B :=
  (Support.spec (CanAdd B) _ le_rfl).2.2 U hu hs

/-- Every set supported by its own members and the sources in `A` lies in `A`. -/
def Closed (C : Finset Cell) (B : Table) (A : Finset Version) : Prop :=
  ∀ U ⊆ C.image Prod.fst, (∀ x ∈ U, x ∈ A ∨ ∃ a ∈ U, CanAdd B a x) → U ⊆ A

theorem closed : Closed C B (retained d C B) :=
  Support.closed (CanAdd B) d C (C.image Prod.fst)

theorem room_mem (hr : Room d C x) : x ∈ retained d C B := by
  have hx : x ∈ C.image Prod.fst := by
    obtain ⟨c, hc, he, _⟩ := hr
    exact Finset.mem_image.mpr ⟨c, hc, he⟩
  have hs : Supported d C B {x} := by simp [Supported, Support.Supported, hr]
  exact maximal (Finset.singleton_subset_iff.mpr hx) hs (Finset.mem_singleton_self _)

/-- Remove key tags of sources outside `A`. Preserve every conflict mark. -/
def trim (A : Finset Version) (B : Table) : Table :=
  B.filter fun p => p.2.1 ∈ A ∨ p.2.2 = none

theorem mem_trim : (i, x, t) ∈ trim A B ↔ (i, x, t) ∈ B ∧ (x ∈ A ∨ t = none) :=
  Finset.mem_filter

theorem add_trim : CanAdd (trim A B) a x ↔ a ∈ A ∧ CanAdd B a x := by
  simp only [canAdd_iff, mem_trim, Option.some_ne_none, or_false, or_true, and_true]
  by_cases h : a ∈ A <;> simp [h]

theorem retained_trim :
    retained d C (trim (retained d C B) B) = retained d C B := by
  apply Finset.Subset.antisymm <;> apply maximal live
  · intro x hx
    exact (supported x hx).imp_right fun ⟨a, ha, h⟩ => ⟨a, ha, (add_trim.mp h).2⟩
  · intro x hx
    exact (supported x hx).imp_right fun ⟨a, ha, h⟩ => ⟨a, ha, add_trim.mpr ⟨ha, h⟩⟩

end Projection

open Projection

/-- Keep the window, the conflict marks and the key tags of the retained sources. -/
def project (d : ℕ) (σ : State) : State :=
  ⟨σ.cells, trim (retained d σ.cells σ.paths) σ.paths⟩

/-- Applying the projection twice gives the same state as applying it once. -/
theorem project_idem (d : ℕ) (σ : State) : project d (project d σ) = project d σ := by
  simp only [project, retained_trim, State.mk.injEq, true_and]
  ext ⟨i, a, t⟩
  simp only [mem_trim, and_assoc, and_self]

end IsolationMonitoring.Optimal.CC.Window
