module

public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Ring

/-!
# A count for two rounds of values

Each of two rounds supplies one value at each coordinate. The values at the
same coordinate must differ. A query of one of the two values identifies its
round. The second round can use an extra value at any coordinate.

If too many first rounds have the same code, some large subfamily has distinct
values at each of at least half the coordinates. Use these values in the second
round. The queries force different final codes. `count_rounds` gives the bound.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.ValueCount

open Finset

variable {J : Type} [Fintype J] {B R q M : ℕ}

/-- Two members with the same value at one of the coordinates in `I` are equal. -/
private def Separate (I : Finset J) (A : Finset (J → Fin R)) : Prop :=
  ∀ i ∈ I, ∀ x ∈ A, ∀ y ∈ A, x i = y i → x = y

private theorem maximal (I : Finset J) (hi : I.Nonempty) (A : Finset (J → Fin R)) :
    ∃ D ⊆ A, Separate I D ∧ ∀ x ∈ A, ∃ p ∈ I ×ˢ D, x p.1 = p.2 p.1 := by
  classical
  let F := A.powerset.filter (Separate I)
  have he : ∅ ∈ F := by simp [F, Separate]
  obtain ⟨D, hd, hm⟩ := F.exists_max_image card ⟨_, he⟩
  obtain ⟨hs, hp⟩ := mem_filter.mp hd
  have hsub := mem_powerset.mp hs
  refine ⟨D, hsub, hp, ?_⟩
  intro x hx
  by_contra! hn
  have hne (i) (hi : i ∈ I) (y) (hy : y ∈ D) : x i ≠ y i :=
    hn (i, y) (mk_mem_product hi hy)
  have hx' : x ∉ D := by
    obtain ⟨i, hi⟩ := hi
    exact fun h => hne i hi x h rfl
  have hmem : insert x D ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hsub), ?_⟩
    intro i hi a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · rfl
    · exact (hne i hi b hb' hab).elim
    · exact (hne i hi a ha' hab.symm).elim
    · exact hp i hi a ha' b hb' hab
  exact (Nat.not_succ_le_self D.card) (by simpa [hx'] using hm _ hmem)

private theorem extract (hb : Fintype.card J ≤ B) (j : ℕ) (I : Finset J)
    (hi : I.card = q + j) (A : Finset (J → Fin R))
    (ha : R ^ q * (B ^ 3) ^ j < A.card)
    (hu : ∀ x ∈ A, ∀ y ∈ A, (∀ i ∈ I, x i = y i) → x = y) :
    ∃ U : Finset J, q ≤ U.card ∧
      ∃ D ⊆ A, Separate U D ∧ Fintype.card J * B < D.card := by
  classical
  induction j generalizing I A with
  | zero =>
    have h : A.card ≤ (univ : Finset (I → Fin R)).card := by
      apply card_le_card_of_injOn (fun x i => x i.val) (fun _ _ => mem_univ _)
      exact fun x hx y hy he => hu x hx y hy fun i h => congrFun he ⟨i, h⟩
    simp [hi] at h
    simp at ha
    exact (ha.not_ge h).elim
  | succ j ih =>
    obtain ⟨D, hd, hp, hm⟩ := maximal I (card_pos.mp (by omega)) A
    by_cases h : Fintype.card J * B < D.card
    · exact ⟨I, by omega, D, hd, hp, h⟩
    let f (x : J → Fin R) := if hx : x ∈ A then (hm x hx).choose else
      ((card_pos.mp (show 0 < I.card by omega)).choose, x)
    have hf (x) (hx : x ∈ A) : f x ∈ I ×ˢ D ∧ x (f x).1 = (f x).2 (f x).1 := by
      simp only [f, dite_eq_left hx]
      exact (hm x hx).choose_spec
    have hcard : (I ×ˢ D).card ≤ B ^ 3 := by
      rw [card_product]
      calc
        _ ≤ B * (B * B) := Nat.mul_le_mul ((card_le_univ I).trans hb)
          ((le_of_not_gt h).trans (Nat.mul_le_mul_right _ hb))
        _ = _ := by ring
    have ht : (I ×ˢ D).card * (R ^ q * (B ^ 3) ^ j) < A.card := by
      apply lt_of_le_of_lt (Nat.mul_le_mul_right _ hcard)
      rw [pow_succ (B ^ 3)] at ha
      exact (show B ^ 3 * (R ^ q * (B ^ 3) ^ j) = R ^ q * ((B ^ 3) ^ j * B ^ 3)
        by ac_rfl).trans_lt ha
    obtain ⟨⟨i, z⟩, hiz, hz⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := f) (fun x hx => (hf x hx).1) ht
    have hi' := (mem_product.mp hiz).1
    have hv (x) (hx : x ∈ A.filter fun y => f y = (i, z)) : x i = z i := by
      obtain ⟨hx, he⟩ := mem_filter.mp hx
      simpa only [he] using (hf x hx).2
    have hsize : (I.erase i).card = q + j := by rw [card_erase_of_mem hi']; omega
    obtain ⟨U, hu', E, he, hs⟩ := ih (I.erase i) hsize _ hz (by
      intro x hx y hy hxy
      apply hu x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      intro k hk
      by_cases e : k = i
      · subst k
        exact (hv x hx).trans (hv y hy).symm
      exact hxy k (mem_erase.mpr ⟨e, hk⟩))
    exact ⟨U, hu', E, he.trans (filter_subset _ _), hs⟩

/-- The second round does not repeat a value at the same coordinate. -/
def Fresh (x : J → Fin R) (y : J → Option (Fin R)) : Prop := ∀ i, y i ≠ some (x i)

private theorem codes (hb : 0 < B) (U : Finset J) (hu : q ≤ U.card)
    (D : Finset (J → Fin R)) (hs : Separate U D) (hd : Fintype.card J * B < D.card)
    (g : (J → Fin R) → (J → Option (Fin R)) → Fin M)
    (step : ∀ x ∈ D, ∀ z ∈ D, ∀ y, Fresh x y → Fresh z y → g x y = g z y)
    (test : ∀ x z y v, Fresh x y → Fresh z v → ∀ i, y i = some (z i) → g x y ≠ g z v) :
    B ^ q ≤ M := by
  classical
  have hc : Fintype.card (Option (U × Fin B)) ≤ Fintype.card D := by
    simpa using Nat.succ_le_of_lt ((Nat.mul_le_mul_right B (card_le_univ U)).trans_lt hd)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have inj {a b : Option (U × Fin B)} (i : U) (he : (e a).val i = (e b).val i) : a = b :=
    e.injective (Subtype.ext (hs i i.property _ (e a).property _ (e b).property he))
  let x := (e none).val
  let y (r : U → Fin B) (i : J) :=
    if hi : i ∈ U then some ((e (some (⟨i, hi⟩, r ⟨i, hi⟩))).val i) else none
  have fresh (r : U → Fin B) : Fresh x (y r) := by
    intro i
    unfold y
    split
    next hi =>
      exact fun h => Option.some_ne_none _ (inj ⟨i, hi⟩ (Option.some.inj h))
    · simp
  have hg : Function.Injective (fun r => g x (y r)) := by
    intro r s he
    funext i
    by_contra hn
    let z := e (some (i, r i))
    have hz : Fresh z.val (y s) := by
      intro j
      unfold y
      split
      next hj =>
        intro h
        have eq : (⟨j, hj⟩, s ⟨j, hj⟩) = (i, r i) :=
          Option.some.inj (inj ⟨j, hj⟩ (Option.some.inj h))
        exact hn ((congrArg s (Prod.mk.inj eq).1).symm.trans (Prod.mk.inj eq).2).symm
      · simp
    have hi : y r i = some (z.val i) := by simp [y, i.property, z]
    exact test x z.val _ _ (fresh r) hz i hi
      (he.trans (step x (e none).property z.val z.property _ (fresh s) hz))
  exact (Nat.pow_le_pow_right hb hu).trans (by
    simpa using Fintype.card_le_of_injective _ hg)

/-- Assume `0 < B` and `2 * q ≤ B`. Each of the `2 * q` coordinates has
`B ^ 4` possible first values.
Let `f` and `g` encode the states after the first and second rounds in `Fin M`.
Assume equal first codes give equal final codes for each common fresh second round.
Take two inputs with fresh second rounds. If a second value of one equals a first
value of the other at the same coordinate, assume their final codes differ.
Then the codes need at least `B ^ q` indices. -/
theorem count_rounds (hj : Fintype.card J = 2 * q) (hb : Fintype.card J ≤ B)
    (hp : 0 < B) (f : (J → Fin (B ^ 4)) → Fin M)
    (g : (J → Fin (B ^ 4)) → (J → Option (Fin (B ^ 4))) → Fin M)
    (step : ∀ x z y, Fresh x y → Fresh z y → f x = f z → g x y = g z y)
    (test : ∀ x z y v, Fresh x y → Fresh z v → ∀ i, y i = some (z i) → g x y ≠ g z v) :
    B ^ q ≤ M := by
  classical
  by_contra! hm
  have he : Fintype.card (Fin M) * ((B ^ 4) ^ q * (B ^ 3) ^ q) <
      Fintype.card (J → Fin (B ^ 4)) := by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, hj]
    refine lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hm ?_) ?_
    · exact Nat.mul_pos (Nat.pow_pos (Nat.pow_pos hp)) (Nat.pow_pos (Nat.pow_pos hp))
    rw [pow_mul, ← mul_pow, ← mul_pow]
    congr 1
    ring
  obtain ⟨b, h⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f he
  obtain ⟨U, hu, D, hd, hs, hm'⟩ := extract hb q univ (by rw [card_univ, hj]; omega)
    _ h (fun _ _ _ _ he => funext fun i => he i (mem_univ _))
  apply hm.not_ge
  exact codes hp U hu D hs hm' g (fun x hx z hz y h₁ h₂ =>
    step x z y h₁ h₂ ((mem_filter.mp (hd hx)).2.trans (mem_filter.mp (hd hz)).2.symm)) test

end IsolationMonitoring.Optimal.CC.Window.ValueCount
