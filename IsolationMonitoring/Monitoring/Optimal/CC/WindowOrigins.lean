module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowProjected

/-!
# Sources for the CC window with covered tags

A row can supply a source `a` to a read of a different version `x` if it has
the tag for `a` and the key of `x`, and has no conflict for `x`. This test also
allows sources that already reach `x`. Thus it can use a different source with
the same tag in the row.

`origins` computes the greatest set of live versions in which each source
has room for a write or has a supplier in the set.
Assume that each live version has its self tag in its version row.
Then closure under suppliers implies `Projection.Closed` (`Closed.projection`).
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Shield

open ManyKeys Projection

/-- A row has the tag from a different source `a` to key `x.1` and no conflict for `x`. -/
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
  Support.Supported (Supplies B) d C A

/-- Keep a source if it has room or a supplier in `A`. -/
def reduce (d : ℕ) (C : Finset Cell) (B : Table) (A : Finset Version) :=
  Support.pass (Supplies B) d C A

/-- Stop when the set is stable or the budget is zero. -/
def loop (d : ℕ) (C : Finset Cell) (B : Table) : ℕ → Finset Version → Finset Version :=
  Support.prune (Supplies B) d C

/-- The greatest supported subset of the live versions. -/
def origins (d : ℕ) (C : Finset Cell) (B : Table) :=
  let L := C.image Prod.fst
  loop d C B L.card L

/-- Each origin is live. -/
theorem live : origins d C B ⊆ C.image Prod.fst :=
  (Support.spec (Supplies B) (d := d) (C := C) (A := C.image Prod.fst) _ le_rfl).1

/-- Each origin has room or another origin supplies it. -/
theorem supported : Supported d C B (origins d C B) :=
  (Support.spec (Supplies B) _ le_rfl).2.1

/-- The origins include every supported set of live versions. -/
theorem maximal (hu : U ⊆ C.image Prod.fst) (hs : Supported d C B U) :
    U ⊆ origins d C B :=
  (Support.spec (Supplies B) _ le_rfl).2.2 U hu hs

/-- A source with room is always an origin. -/
theorem room_mem (hr : Room d C x) : x ∈ origins d C B := by
  have hx : x ∈ C.image Prod.fst := Projection.live (Projection.room_mem (B := B) hr)
  exact maximal (d := d) (B := B) (Finset.singleton_subset_iff.mpr hx)
    (by simp [Supported, Support.Supported, hr]) (Finset.mem_singleton_self _)

/-- A set contains each live subset that can supply all its members outside the set. -/
def Closed (C : Finset Cell) (B : Table) (A : Finset Version) : Prop :=
  ∀ U ⊆ C.image Prod.fst, (∀ x ∈ U, x ∈ A ∨ ∃ a ∈ U, Supplies B a x) → U ⊆ A

/-- The set of origins is closed. -/
theorem closed : Closed C B (origins d C B) :=
  Support.closed (Supplies B) d C (C.image Prod.fst)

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
