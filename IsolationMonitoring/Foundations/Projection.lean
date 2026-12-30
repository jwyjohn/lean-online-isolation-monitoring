module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-!
# Counting two successive codes of a table

An input supplies a table of old values. An extension selects coordinates and supplies
a different value at each selected coordinate. The first code determines the second
code for a fixed extension. The second code must separate a new value of one input
from an old value of another input at the same selected coordinate.

Fix the first code and project its tables to a set of coordinates. If a table has no
neighbor that differs only at one specified coordinate, delete it. Charge the deletion
to the projection that omits this coordinate. In the remaining set, each table gives a
different second code. The theorem `two_codes` counts both codes and the projections.
-/

@[expose] public section

namespace IsolationMonitoring.Projection

open Finset

variable {ι : Type} [DecidableEq ι] {a N : ℕ}

/-- A table with `a+1` choices at each coordinate. -/
abbrev Table (ι : Type) (a : ℕ) := ι → Fin (a+1)

/-- The new and old values differ at all selected coordinates. -/
def Avoids (s : Finset ι) (x y : Table ι a) : Prop := ∀ i ∈ s, x i ≠ y i

/-- Keep the coordinates in `s` and set every other entry to zero. -/
private def project (s : Finset ι) (x : Table ι a) : Table ι a :=
  fun i => if i ∈ s then x i else 0

/-- Each entry at a selected coordinate can change on its own. -/
private def Flexible (s : Finset ι) (t : Finset (Table ι a)) : Prop :=
  ∀ y ∈ t, ∀ i ∈ s, ∃ z ∈ t, z i ≠ y i ∧ ∀ j, j ≠ i → z j = y j

private theorem Flexible.avoid {s : Finset ι} {t : Finset (Table ι a)}
    (h : Flexible s t) (z : Table ι a) {y} (hy : y ∈ t) :
    ∃ x ∈ t, Avoids s x z ∧ ∀ i, y i ≠ z i → x i = y i := by
  have aux (r : Finset ι) (hr : r ⊆ s) :
      ∃ x ∈ t, Avoids r x z ∧ ∀ i, y i ≠ z i → x i = y i := by
    induction r using Finset.induction_on with
    | empty => exact ⟨y,hy,by simp [Avoids],fun _ _ => rfl⟩
    | @insert i r hi ih =>
      obtain ⟨x,hx,ha,he⟩ := ih (subset_trans (subset_insert _ _) hr)
      by_cases hne : x i = z i
      · obtain ⟨w,hw,hwi,hwj⟩ := h x hx i (hr (mem_insert_self _ _))
        refine ⟨w,hw,?_,?_⟩
        · intro j hj
          rcases mem_insert.mp hj with rfl | hj
          · exact hne ▸ hwi
          · rw [hwj j (by rintro rfl; contradiction)]
            exact ha j hj
        · intro j hj
          have hji : j ≠ i := by rintro rfl; exact hj ((he j hj).symm.trans hne)
          exact (hwj j hji).trans (he j hj)
      · refine ⟨x,hx,?_,he⟩
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact hne
        · exact ha j hj
  exact aux s (Subset.refl _)

variable [Fintype ι]

/-- Projections that omit one coordinate. Include the omitted coordinate in the code. -/
private def shadows (s : Finset ι) (t : Finset (Table ι a)) :=
  s.biUnion fun i => t.image fun x => (i,project (s.erase i) x)

private theorem shadows_bound (s : Finset ι) (t : Finset (Table ι a))
    (hf : ∀ x ∈ t, project s x = x)
    (hc : ∀ u ⊆ t, Flexible s u → u.card ≤ N) : t.card ≤ N + (shadows s t).card := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases h : Flexible s t
    · exact (hc t (Subset.refl _) h).trans (Nat.le_add_right _ _)
    unfold Flexible at h
    push Not at h
    obtain ⟨y,hy,i,hi,h⟩ := h
    have hs := erase_ssubset hy
    have hh := ih _ hs (fun x hx => hf x (hs.1 hx))
      (fun u hu => hc u (Subset.trans hu hs.1))
    have lt : shadows s (t.erase y) ⊂ shadows s t := by
      constructor
      · intro b hb
        obtain ⟨j,hj,he⟩ := mem_biUnion.mp hb
        exact mem_biUnion.mpr ⟨j,hj,image_mono _ hs.1 he⟩
      · intro sub
        have hm : (i,project (s.erase i) y) ∈ shadows s t :=
          mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hy⟩
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp (sub hm)
        obtain ⟨x,hx,he⟩ := mem_image.mp hj
        obtain ⟨rfl,hp⟩ := Prod.mk.inj he
        obtain ⟨hne,hx⟩ := mem_erase.mp hx
        have eq (k) (hk : k ≠ j) : x k = y k := by
          have he := congrFun hp k
          have hx' := congrFun (hf x hx) k
          have hy' := congrFun (hf y hy) k
          by_cases hks : k ∈ s
          · simpa [project,hk,hks] using he
          · simp [project,hks] at hx' hy'
            exact hx'.symm.trans hy'
        have he : x j ≠ y j := by
          intro he
          apply hne
          exact funext fun k => if hk : k = j then hk.symm ▸ he else eq k hk
        obtain ⟨k,hk,hne⟩ := h x hx he
        exact hne (eq k hk)
    have := card_lt_card lt
    have := card_erase_add_one hy
    omega

/-- If each flexible subset of each projection has at most `N` members, the whole
table family has at most `N * (M+1)^M` members, with `M` coordinates. -/
private theorem projections_bound (t : Finset (Table ι a))
    (hc : ∀ s, ∀ u ⊆ t.image (project s), Flexible s u → u.card ≤ N) :
    t.card ≤ N * (Fintype.card ι + 1) ^ Fintype.card ι := by
  let M := Fintype.card ι
  have aux (s : Finset ι) : (t.image (project s)).card ≤ N * (M+1)^s.card := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      have hf (x) (hx : x ∈ t.image (project s)) : project s x = x := by
        obtain ⟨y,_,rfl⟩ := mem_image.mp hx
        funext i
        by_cases hi : i ∈ s <;> simp [project,hi]
      refine (shadows_bound s _ hf (hc s)).trans ?_
      by_cases hs : s = ∅
      · simp [hs,shadows]
      let b := N * (M+1)^(s.card-1)
      have hb : (shadows s (t.image (project s))).card ≤ s.card * b := by
        apply card_biUnion_le_card_mul
        intro i hi
        have he : (t.image (project s)).image (fun x => (i,project (s.erase i) x)) =
            (t.image (project (s.erase i))).image (Prod.mk i) := by
          rw [image_image,image_image]
          apply image_congr
          intro x _
          simp only [Function.comp_apply,Prod.mk.injEq,true_and]
          funext j
          by_cases h : j ∈ s <;> simp [project,h]
        rw [he]
        refine card_image_le.trans ?_
        have := ih _ (erase_ssubset hi)
        rwa [card_erase_of_mem hi] at this
      have hn : N ≤ b := by
        simpa [b] using Nat.mul_le_mul_left N (show 1 ≤ (M+1)^(s.card-1) from
          Nat.pow_pos (Nat.succ_pos _))
      have he : N * (M+1)^s.card = b + M*b := by
        conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ s.card from card_pos.mpr
          (ne_empty_iff_nonempty.mp hs)),pow_succ]
        unfold b
        ring
      rw [he]
      exact Nat.add_le_add hn (hb.trans (Nat.mul_le_mul_right b s.card_le_univ))
  have he : project (Finset.univ : Finset ι) = (id : Table ι a → Table ι a) := by
    funext x i
    simp [project]
  simpa [he,M] using aux univ

/-- Fix the selected coordinates and require different old and new values there.
Suppose the first code and the new table determine the second code. For equal
second codes, suppose a new value at any selected coordinate differs from the old
value there in the other input. If each code has at most `N` values, this bounds
the number of tables over the alphabet of size `a+1`. -/
theorem two_codes (f : Table ι a → Fin N)
    (g : Table ι a → Finset ι → Table ι a → Fin N)
    (step : ∀ x w s y, f x = f w → Avoids s x y → Avoids s w y → g x s y = g w s y)
    (sep : ∀ x w s y z, Avoids s x y → Avoids s w z → g x s y = g w s z → Avoids s w y) :
    (a+1)^Fintype.card ι ≤ (N * (Fintype.card ι + 1)^Fintype.card ι) * N := by
  suffices (univ : Finset (Table ι a)).card ≤
      (N * (Fintype.card ι + 1)^Fintype.card ι) * (univ : Finset (Fin N)).card by
    simpa [Table] using this
  apply card_le_mul_card_image_of_maps_to (f := f) (fun _ _ => mem_univ _)
  intro c _
  apply projections_bound
  intro s u hu h
  have lift (y) (hy : y ∈ u) :
      ∃ x, f x = c ∧ ∀ i ∈ s, x i = y i := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hu hy)
    exact ⟨x,(mem_filter.mp hx).2,fun i hi => by simp [project,hi]⟩
  have get (y) (hy : y ∈ u) z :
      ∃ x, f x = c ∧ Avoids s x z ∧ ∀ i ∈ s, y i ≠ z i → x i = y i := by
    obtain ⟨w,hw,ha,he⟩ := h.avoid z hy
    obtain ⟨x,hx,hw'⟩ := lift w hw
    exact ⟨x,hx,fun i hi => (hw' i hi).symm ▸ ha i hi,
      fun i hi hn => (hw' i hi).trans (he i hn)⟩
  let send (y : Table ι a) := if hy : y ∈ u then g (get y hy y).choose s y else c
  rw [← Fintype.card_fin N,← card_univ]
  apply card_le_card_of_injOn send (fun _ _ => mem_univ _)
  intro y hy z hz he
  change y ∈ u at hy
  change z ∈ u at hz
  simp only [send,dite_eq_left hy,dite_eq_left hz] at he
  obtain ⟨x,hx,ha,hb⟩ := get y hy z
  have e := step _ x s z ((get z hz z).choose_spec.1.trans hx.symm)
    (get z hz z).choose_spec.2.1 ha
  have hn := sep _ _ _ _ _ (get y hy y).choose_spec.2.1 ha (he.trans e)
  funext i
  by_cases hi : i ∈ s
  · exact not_not.mp fun hne => hn i hi (hb i hi hne)
  · obtain ⟨_,_,rfl⟩ := mem_image.mp (hu hy)
    obtain ⟨_,_,rfl⟩ := mem_image.mp (hu hz)
    simp [project,hi]

end IsolationMonitoring.Projection

namespace IsolationMonitoring.SI.Front

/-- Alias of `IsolationMonitoring.Projection.Table`. -/
abbrev Table (ι : Type) (a : ℕ) := IsolationMonitoring.Projection.Table ι a

/-- Alias of `IsolationMonitoring.Projection.Avoids`. -/
abbrev Avoids {ι : Type} {a : ℕ} (s : Finset ι)
    (x y : Table ι a) : Prop := ∀ i ∈ s, x i ≠ y i

/-- Alias of `IsolationMonitoring.Projection.two_codes`. -/
alias two_codes := IsolationMonitoring.Projection.two_codes

end IsolationMonitoring.SI.Front
