module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators

/-!
# A small set that meets each large subset

Consider at most `2^b` subsets of a nonempty finite set and a positive integer `R`.
Assume each subset has relative size at least `1/R`. Choose an element that meets
as many remaining subsets as possible. After `R` choices at most half remain.
Thus `R * (b+1)` elements suffice to meet all the subsets.

In the application at depth two, each state after a pair of writes gives one subset
of states after writes to other keys. A read in the writer session must still
distinguish the two values in each of these states.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front.Pair

open Finset

variable {α β : Type} [DecidableEq α] {T : Finset α} {R b : ℕ}

private theorem hit_many (hT : T.Nonempty) (s : Finset β) (t : β → Finset α)
    (ht : ∀ i ∈ s, t i ⊆ T) (h : ∀ i ∈ s, T.card ≤ R*(t i).card) :
    ∃ x ∈ T, s.card ≤ R * (s.filter fun i => x ∈ t i).card := by
  let n (x : α) := (s.filter fun i => x ∈ t i).card
  obtain ⟨x,hx,hm⟩ := T.exists_max_image n hT
  have eq : ∑ y ∈ T, n y = ∑ i ∈ s, (t i).card := by
    simp only [n,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [← card_filter]
    exact congrArg card (show T.filter (fun y => y ∈ t i) = t i by
      ext y
      rw [mem_filter,and_iff_right_of_imp (fun hy => ht i hi hy)])
  refine ⟨x,hx,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hT)
  calc
    _ = ∑ _i ∈ s, T.card := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ s, R*(t i).card := sum_le_sum h
    _ = R * ∑ y ∈ T, n y := by rw [← mul_sum,eq]
    _ ≤ R * ∑ _y ∈ T, n x := Nat.mul_le_mul_left _ (sum_le_sum hm)
    _ = _ := by simp [n,Nat.mul_left_comm]

private theorem hit_half (hT : T.Nonempty) (hr : 0 < R) (s : Finset β) (t : β → Finset α)
    (ht : ∀ i ∈ s, t i ⊆ T) (h : ∀ i ∈ s, T.card ≤ R*(t i).card) :
    ∃ w : Finset α, w.card ≤ R ∧ ∃ u ⊆ s, 2*u.card ≤ s.card ∧
      ∀ i ∈ s, i ∈ u ∨ ∃ x ∈ w, x ∈ t i := by
  have aux (n : ℕ) : ∃ w : Finset α, w.card ≤ n ∧ ∃ u ⊆ s, (R+n)*u.card ≤ R*s.card ∧
      ∀ i ∈ s, i ∈ u ∨ ∃ x ∈ w, x ∈ t i := by
    induction n with
    | zero => exact ⟨∅,le_rfl,s,Subset.refl _,le_rfl,fun _ hi => Or.inl hi⟩
    | succ n ih =>
      obtain ⟨w,hw,u,hu,hn,hc⟩ := ih
      obtain ⟨x,_,hx⟩ := hit_many hT u t (fun i hi => ht i (hu hi)) (fun i hi => h i (hu hi))
      let v := u.filter fun i => x ∉ t i
      have hv : v ⊆ u := filter_subset _ _
      refine ⟨insert x w,(card_insert_le _ _).trans (Nat.succ_le_succ hw),v,
        Subset.trans hv hu,?_,?_⟩
      · have he : (u.filter fun i => x ∈ t i).card + v.card = u.card :=
          card_filter_add_card_filter_not _
        have he' := congrArg (R * ·) he
        rw [Nat.mul_add] at he'
        have := card_le_card hv
        have := Nat.mul_le_mul_left n (card_le_card hv)
        rw [Nat.add_mul] at hn
        rw [Nat.add_mul,Nat.succ_mul]
        omega
      · intro i hi
        rcases hc i hi with hu | ⟨y,hy,he⟩
        · by_cases hm : x ∈ t i
          · exact Or.inr ⟨x,mem_insert_self _ _,hm⟩
          · exact Or.inl (mem_filter.mpr ⟨hu,hm⟩)
        · exact Or.inr ⟨y,mem_insert_of_mem hy,he⟩
  obtain ⟨w,hw,u,hu,he,hc⟩ := aux R
  rw [← Nat.mul_two,Nat.mul_assoc] at he
  exact ⟨w,hw,u,hu,Nat.le_of_mul_le_mul_left he hr,hc⟩

/-- For positive `R`, a nonempty finite set `T` and at most `2^b` subsets of relative
size at least `1/R`, a set of at most `R*(b+1)` elements meets every subset. -/
theorem hit_all (hT : T.Nonempty) (hr : 0 < R) (s : Finset β) (t : β → Finset α)
    (ht : ∀ i ∈ s, t i ⊆ T) (h : ∀ i ∈ s, T.card ≤ R*(t i).card) (hs : s.card ≤ 2^b) :
    ∃ w : Finset α, w.card ≤ R*(b+1) ∧ ∀ i ∈ s, ∃ x ∈ w, x ∈ t i := by
  induction b generalizing s with
  | zero =>
    obtain ⟨w,hw,u,_,he,hc⟩ := hit_half hT hr s t ht h
    refine ⟨w,by simpa using hw,fun i hi => (hc i hi).resolve_left ?_⟩
    intro hu
    have := card_pos.mpr (show u.Nonempty from ⟨i,hu⟩)
    rw [Nat.pow_zero] at hs
    omega
  | succ b ih =>
    obtain ⟨w,hw,u,hu,he,hc⟩ := hit_half hT hr s t ht h
    rw [Nat.pow_succ] at hs
    obtain ⟨v,hv,hg⟩ := ih u (fun i hi => ht i (hu hi)) (fun i hi => h i (hu hi)) (by omega)
    refine ⟨v ∪ w,(card_union_le _ _).trans ?_,fun i hi => ?_⟩
    · rw [Nat.mul_succ]
      exact Nat.add_le_add hv hw
    · rcases hc i hi with hm | ⟨x,hx,hx'⟩
      · obtain ⟨x,hx,hx'⟩ := hg i hm
        exact ⟨x,mem_union_left _ hx,hx'⟩
      · exact ⟨x,mem_union_right _ hx,hx'⟩

end IsolationMonitoring.SI.Front.Pair
