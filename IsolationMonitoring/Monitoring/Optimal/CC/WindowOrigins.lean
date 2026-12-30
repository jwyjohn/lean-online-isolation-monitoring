module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowProjected

/-!
# Sources for the CC window with covered tags

A row can supply a source `a` to a read of a different version `x` if it has
the tag for `a` and the key of `x`, and has no conflict for `x`. This test also
allows sources that already reach `x`. Thus it can use a different source with
the same tag in the row.

`origins` computes the greatest set of live versions in which each source
has room for a write or has a supplier in the set. Each set closed under this
test is also closed under the test of `Projection.scan_trim`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Shield

open ManyKeys Projection

/-- A row permits a read of `x` and has the tag for another source `a` and key `x.1`. -/
def Supplies (B : Table) (a x : Version) : Prop :=
  a ≠ x ∧ ∃ p ∈ B, p.2 = (a, some x.1) ∧ (p.1, x, none) ∉ B

/-- Test the marks of a finite table. -/
instance (B : Table) (a x : Version) : Decidable (Supplies B a x) := by
  unfold Supplies
  infer_instance

variable {d n : ℕ} {C : Finset Cell} {B D : Table} {A U : Finset Version}
  {a x : Version}

/-- The supply test with an explicit row index. -/
theorem supplies_iff : Supplies B a x ↔
    a ≠ x ∧ ∃ i, (i, a, some x.1) ∈ B ∧ (i, x, none) ∉ B := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨i, m⟩, hm, he, hn⟩
    exact ⟨i, he ▸ hm, hn⟩
  · rintro ⟨i, hm, hn⟩
    exact ⟨_, hm, rfl, hn⟩

/-- Each source has room or a supplier in the set. -/
def Supported (d : ℕ) (C : Finset Cell) (B : Table) (A : Finset Version) : Prop :=
  ∀ x ∈ A, Room d C x ∨ ∃ a ∈ A, Supplies B a x

/-- Remove sources without room or a supplier. -/
def reduce (d : ℕ) (C : Finset Cell) (B : Table) (A : Finset Version) :=
  A.filter fun x => Room d C x ∨ ∃ a ∈ A, Supplies B a x

/-- Stop when the set is stable or the budget is zero. -/
def loop (d : ℕ) (C : Finset Cell) (B : Table) :
    ℕ → Finset Version → Finset Version
  | 0, A => A
  | n + 1, A =>
    let U := reduce d C B A
    if U = A then A else loop d C B n U

/-- The greatest supported subset of the live versions. -/
def origins (d : ℕ) (C : Finset Cell) (B : Table) :=
  let L := C.image Prod.fst
  loop d C B L.card L

private theorem spec (n : ℕ) (hn : A.card ≤ n) :
    let V := loop d C B n A
    V ⊆ A ∧ Supported d C B V ∧ ∀ U ⊆ A, Supported d C B U → U ⊆ V := by
  induction n generalizing A with
  | zero =>
    have h : A = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [h, loop, Supported]
  | succ n ih =>
    have hs : reduce d C B A ⊆ A := Finset.filter_subset _ _
    rw [loop]
    dsimp only
    split
    next he =>
      refine ⟨Finset.Subset.refl _, fun x hx => ?_, fun _ h _ => h⟩
      exact (Finset.mem_filter.mp (he.symm.subset hx)).2
    next he =>
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, he⟩)
      obtain ⟨h, h', hmax⟩ := ih (A := reduce d C B A) (by omega)
      refine ⟨h.trans hs, h', fun U hu hp => hmax U (fun x hx => ?_) hp⟩
      refine Finset.mem_filter.mpr ⟨hu hx, (hp x hx).imp_right ?_⟩
      rintro ⟨b, hb, hc⟩
      exact ⟨b, hu hb, hc⟩

/-- Each origin is live. -/
theorem live : origins d C B ⊆ C.image Prod.fst :=
  (spec _ le_rfl).1

/-- Each origin has room or another origin supplies it. -/
theorem supported : Supported d C B (origins d C B) :=
  (spec _ le_rfl).2.1

/-- The origins include every supported set of live versions. -/
theorem maximal (hu : U ⊆ C.image Prod.fst) (hs : Supported d C B U) :
    U ⊆ origins d C B :=
  (spec _ le_rfl).2.2 U hu hs

/-- A source with room is always an origin. -/
theorem room_mem (hr : Room d C x) : x ∈ origins d C B := by
  have hx : x ∈ C.image Prod.fst := Projection.live (Projection.room_mem (B := B) hr)
  exact maximal (d := d) (B := B) (Finset.singleton_subset_iff.mpr hx)
    (by simp [Supported, hr]) (Finset.mem_singleton_self _)

/-- A set contains each live subset that can supply all its members outside the set. -/
def Closed (C : Finset Cell) (B : Table) (A : Finset Version) : Prop :=
  ∀ U ⊆ C.image Prod.fst, (∀ x ∈ U, x ∈ A ∨ ∃ a ∈ U, Supplies B a x) → U ⊆ A

/-- The set of origins is closed. -/
theorem closed : Closed C B (origins d C B) := by
  intro U hu hs
  suffices U ∪ origins d C B ⊆ origins d C B from fun _ h => this (Finset.mem_union_left _ h)
  apply maximal (Finset.union_subset hu live)
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · rcases hs x hx with hx | ⟨b, hb, he⟩
    · exact (supported x hx).imp_right fun ⟨b, hb, h⟩ => ⟨b, Finset.mem_union_right _ hb, h⟩
    · exact .inr ⟨b, Finset.mem_union_left _ hb, he⟩
  · exact (supported x hx).imp_right fun ⟨b, hb, h⟩ => ⟨b, Finset.mem_union_right _ hb, h⟩

/-- In a table with a self tag for each live version, closure under suppliers
implies closure under the possible new paths of the projected checker. -/
theorem Closed.projection (h : Closed C B A)
    (hr : ∀ x ∈ C.image Prod.fst, (Sum.inr x, x, some x.1) ∈ B) :
    Projection.Closed C B A := by
  intro U hu hs
  apply h U hu
  intro x hx
  refine (hs x hx).imp_right ?_
  rintro ⟨a, ha, hn, hi⟩
  exact ⟨a, ha, fun e => hn (e.symm ▸ hr _ (hu hx)), hi⟩

end IsolationMonitoring.Optimal.CC.Window.Shield
