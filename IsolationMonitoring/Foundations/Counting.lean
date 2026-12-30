module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Lemmas about counting

This file contains lemmas about natural numbers, lists, and finite sets. They do not speak about
histories. The results on the number of states, bits, and queries use them.

## Main definitions

* `orderedPairs L`: the pairs of an earlier and a later element of a list.
* `lastBelow p n`: the largest index below `n` that satisfies `p`.

## Main statements

Sets and lists:

* `ncard_eq_length`, `ncard_le_length`: the number of elements of a set and the length of a list.
* `length_flatMap_le`: a bound on the length of a joined list.
* `List.cons_map_range_succ`, `List.cons_flatMap_range_succ` (using
  `List.flatMap_if_succ_lt_succ_eq_map_succ`): the map on `range (p + 1)` is
  the first entry and the entries at `i + 1`.
* `length_orderedPairs`, `mem_orderedPairs`: the number of ordered pairs and their members.
* `ncard_pairs_below`: the number of pairs `(i, j)` with `j ∈ s` and `i < f j`.
* `mem_iff_lt_ncard`: a finite set of natural numbers that is closed downward contains the numbers
  below its number of elements.
* `lastBelow_some`, `exists_lastBelow`: the properties of `lastBelow`.

Natural numbers:

* `two_pow_le_factorial_succ`: `2 ^ N ≤ (N + 1)!`.
* `pow_half_le_factorial`: `d ^ (d / 2) ≤ d!`.
* `half_mul_log_le_of_factorial_le`: `N ! ≤ 2 ^ b` gives `(N / 2) * Nat.log 2 (N / 2) ≤ b`.
* `exists_pow_lt_two_pow`: for some `N`, the number `2 ^ N` is larger than a polynomial in `N`.
* `exists_hash`: let a finite set of pairs have two different values in each pair. For each `q > 0`,
  a hash with `q` results gives the same result for at most the fraction `1 / q` of the pairs.
-/

@[expose] public section

namespace IsolationMonitoring

open scoped Nat

/-! ### Sets and lists -/

/-- The number of elements of a set is the length of each list without duplicates that has the
same elements. -/
theorem ncard_eq_length {α : Type*} [DecidableEq α] {S : Set α} {L : List α} (hL : L.Nodup)
    (h : ∀ x, x ∈ L ↔ x ∈ S) : S.ncard = L.length := by
  have hS : S = {x | x ∈ L} := Set.ext fun x => (h x).symm
  rw [hS, List.ncard_ofPred_mem, List.dedup_eq_self.mpr hL]

/-- If a list contains each element of a set, the set has at most as many elements as the list. -/
theorem ncard_le_length {α : Type*} [DecidableEq α] {S : Set α} {L : List α}
    (h : ∀ x ∈ S, x ∈ L) : S.ncard ≤ L.length := by
  have hS : S ⊆ {x | x ∈ L} := h
  refine (Set.ncard_le_ncard hS (List.finite_toSet L)).trans ?_
  rw [List.ncard_ofPred_mem]
  exact (List.dedup_sublist L).length_le

/-- If each element gives a list of at most `c` elements, the joined list has at most
`c * L.length` elements. -/
theorem length_flatMap_le {α β : Type*} (c : ℕ) (f : α → List β) (L : List α)
    (h : ∀ x ∈ L, (f x).length ≤ c) : (L.flatMap f).length ≤ c * L.length := by
  rw [List.length_flatMap, Nat.mul_comm]
  simpa only [List.length_map, Nat.nsmul_eq_mul] using
    List.sum_le_length_nsmul (L.map fun x => (f x).length) c (by simpa using h)

/-- If every index in `l` is below `q`, the conditional shifted flat map equals its map. -/
theorem List.flatMap_if_succ_lt_succ_eq_map_succ {α : Type} (h : ℕ → α) (q : ℕ)
    (l : List ℕ)
    (hl : ∀ i ∈ l, i < q) :
    l.flatMap (fun i => if i+1 < q+1 then [h (i+1)] else []) =
      l.map (fun i => h (i+1)) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hi : i < q := hl i (by simp)
    have htail : ∀ j ∈ l, j < q := fun j hj => hl j (by simp [hj])
    simp only [List.flatMap_cons,List.map_cons]
    rw [ite_eq_left (by omega)]
    rw [ih htail]
    rfl

/-- Prepending `h 0` to shifted values over `range p` gives the map over `range (p+1)`. -/
theorem List.cons_map_range_succ {α : Type} (h : ℕ → α) (p : ℕ) :
    [h 0] ++ (List.range p).map (fun i => h (i+1)) =
      (List.range (p+1)).map h := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hi := congrArg (fun l => l ++ [h (p+1)]) ih
    simpa [List.range_succ,List.map_append,List.map_singleton,List.append_assoc] using hi

/-- A shifted flat map over `range (p+1)` equals the map over that range. -/
theorem List.cons_flatMap_range_succ {α : Type} (h : ℕ → α) (p : ℕ) :
    [h 0] ++ (List.range (p+1)).flatMap (fun i =>
      if i+1 < p+1 then [h (i+1)] else []) =
      (List.range (p+1)).map h := by
  rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
  have hf := List.flatMap_if_succ_lt_succ_eq_map_succ h p (List.range p) (by
    intro i hi
    exact List.mem_range.mp hi)
  rw [hf]
  simpa [List.range_succ] using List.cons_map_range_succ h p

/-- The pairs of an earlier element and a later element of a list. -/
def orderedPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | x :: L => L.map (Prod.mk x) ++ orderedPairs L

theorem length_orderedPairs {α : Type*} (L : List α) :
    (orderedPairs L).length = L.length * (L.length - 1) / 2 := by
  have h : 2 * (orderedPairs L).length = L.length * (L.length - 1) := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [orderedPairs, List.length_append, List.length_map, Nat.mul_add, ih, List.length_cons,
        Nat.add_sub_cancel]
      cases L.length with
      | zero => rfl
      | succ n =>
        rw [Nat.add_sub_cancel]
        ring
  omega

theorem mem_orderedPairs {α : Type*} {L : List α} {i j : ℕ} {x y : α} (hij : i < j)
    (hx : L[i]? = some x) (hy : L[j]? = some y) : (x, y) ∈ orderedPairs L := by
  induction L generalizing i j with
  | nil => simp at hx
  | cons z L ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hij)
    rw [List.getElem?_cons_succ] at hy
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hx
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getElem? hy))
    | succ i => exact List.mem_append_right _ (ih (Nat.lt_of_succ_lt_succ hij) hx hy)

/-- The number of pairs `(i, j)` with `j ∈ s` and `i < f j` is the sum of `f j` for `j ∈ s`. -/
theorem ncard_pairs_below (s : Finset ℕ) (f : ℕ → ℕ) :
    {p : ℕ × ℕ | p.2 ∈ s ∧ p.1 < f p.2}.ncard = ∑ j ∈ s, f j := by
  have himg : {p : ℕ × ℕ | p.2 ∈ s ∧ p.1 < f p.2} =
      (fun x : (_ : ℕ) × ℕ => (x.2, x.1)) '' (s.sigma fun j => Finset.range (f j)) := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, Finset.mem_sigma,
      Finset.mem_range]
    constructor
    · exact fun h => ⟨⟨j, i⟩, h, rfl⟩
    · rintro ⟨⟨j', i'⟩, h, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact h
  have hinj : Function.Injective fun x : (_ : ℕ) × ℕ => (x.2, x.1) := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  rw [himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_sigma]
  simp

/-- Let `S` be a finite set of natural numbers that is closed downward. Then `S` contains `i` if and
only if `i` is less than the number of elements of `S`. -/
theorem mem_iff_lt_ncard {S : Set ℕ} (hS : S.Finite) (hlow : ∀ i ∈ S, ∀ j < i, j ∈ S) {i : ℕ} :
    i ∈ S ↔ i < S.ncard := by
  have h : IsLowerSet S := by
    intro j k hj hk
    exact hj.lt_or_eq.elim (fun hlt => hlow _ hk _ hlt) (fun e => e.symm ▸ hk)
  obtain rfl | ⟨n, rfl⟩ := h.eq_univ_or_Iio
  · exact absurd hS Set.infinite_univ
  · rw [Set.ncard_Iio_nat, Set.mem_Iio]

/-- The largest index below `n` that satisfies `p`. -/
def lastBelow (p : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | n + 1 => if p n then some n else lastBelow p n

theorem lastBelow_some {p : ℕ → Bool} {n i : ℕ} (h : lastBelow p n = some i) :
    i < n ∧ p i = true := by
  induction n with
  | zero => exact absurd h (by simp [lastBelow])
  | succ n ih =>
    unfold lastBelow at h
    split at h
    · rename_i hp
      obtain rfl := Option.some.inj h
      exact ⟨Nat.lt_succ_self _, hp⟩
    · exact ⟨Nat.lt_succ_of_lt (ih h).1, (ih h).2⟩

theorem exists_lastBelow {p : ℕ → Bool} {n i : ℕ} (hi : i < n) (hp : p i = true) :
    ∃ m, lastBelow p n = some m ∧ i ≤ m := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    unfold lastBelow
    split
    · exact ⟨n, rfl, Nat.lt_succ_iff.mp hi⟩
    · rename_i hn
      exact ih (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) fun e => hn (e ▸ hp))

/-! ### Natural numbers -/

/-- The tests `i < a` for all `i < m` determine the value of `a`. -/
theorem Fin.ext_of_lt_iff {m : ℕ} {a b : Fin (m+1)}
    (h : ∀ i : Fin m, i.val < a.val ↔ i.val < b.val) : a = b := by
  apply Fin.ext
  rcases lt_trichotomy a.val b.val with he | he | he
  · exact (Nat.lt_irrefl _ ((h ⟨a,by omega⟩).mpr he)).elim
  · exact he
  · exact (Nat.lt_irrefl _ ((h ⟨b,by omega⟩).mp he)).elim

namespace SI.Front

/-- Alias of `IsolationMonitoring.Fin.ext_of_lt_iff`. -/
alias cut_unique := IsolationMonitoring.Fin.ext_of_lt_iff

end SI.Front

/-- The number of words of length `m` on `n` letters is at most `2 ^ (m * Nat.clog 2 n)`. -/
theorem pow_le_two_pow_clog (n m : ℕ) : n ^ m ≤ 2 ^ (m * Nat.clog 2 n) := by
  rw [Nat.mul_comm m, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _

/-- A product bound gives a sum bound on the ceiling logarithm. -/
theorem clog_factor {x a b : ℕ} (h : x ≤ a*b) :
    Nat.clog 2 x ≤ Nat.clog 2 a + Nat.clog 2 b := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_add]
  exact h.trans (Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _)
    (Nat.le_pow_clog Nat.one_lt_two _))

/-- For positive `a`, an upper bound of `m+a` gives an upper bound of `(m+1)*a`. -/
theorem le_succ_mul_of_le_add {m a b : ℕ} (ha : 1 ≤ a) (h : b ≤ m+a) :
    b ≤ (m+1)*a := by
  rw [Nat.succ_mul]
  exact h.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ha) _)

/-- Halve `n` before adding one. Two extra bits cover the original ceiling logarithm. -/
theorem half_log (n : ℕ) : Nat.clog 2 (n+1) ≤ Nat.log 2 (n/2+1) + 2 := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_succ]
  have := Nat.lt_pow_succ_log_self Nat.one_lt_two (n/2+1)
  omega

/-- For fixed `u` and `v`, the ceiling logarithm eventually exceeds this affine
function of the second ceiling logarithm with offset three. -/
theorem log_gap (u v : ℕ) :
    ∃ N, ∀ V ≥ N, u * Nat.clog 2 (Nat.clog 2 V+3) + v < Nat.clog 2 V := by
  let a := 2*(2*u+v+3)+2
  refine ⟨2^(2^a),fun V hv => ?_⟩
  let x := Nat.clog 2 V
  let y := Nat.clog 2 (x+3)
  let n := (y-1)/2
  have hy : a ≤ y := by
    have h : 2^a ≤ x := by
      have := Nat.clog_mono_right 2 hv
      rwa [Nat.clog_pow _ _ Nat.one_lt_two] at this
    have := Nat.clog_mono_right 2 (h.trans (Nat.le_add_right x 3))
    rwa [Nat.clog_pow _ _ Nat.one_lt_two] at this
  have hn : 2*u+v+3 ≤ n+1 := by unfold a at hy; unfold n; omega
  have ht : y ≤ 2*(n+1) := by unfold n; omega
  have h₁ : u*y + v + 3 ≤ (n+1)*(n+1) := by
    apply le_trans _ (Nat.mul_le_mul_right _ hn)
    have hm := Nat.mul_le_mul_left u ht
    rw [← Nat.mul_assoc,Nat.mul_comm u 2] at hm
    have hp := Nat.mul_le_mul_left (v+3) (show 1 ≤ n+1 by omega)
    rw [Nat.mul_one] at hp
    rw [Nat.add_assoc (2*u),Nat.add_mul]
    omega
  have h₂ : (n+1)*(n+1) ≤ 2^(2*n) := by
    rw [Nat.two_mul,Nat.pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self
  have h₃ : 2^(2*n) < x+3 := Nat.pow_lt_of_lt_clog (by
    change 2*n < y
    unfold a at hy
    unfold n
    omega)
  change u*y + v < x
  omega

/-- The number `2 ^ N` is at most `(N + 1)!`. -/
theorem two_pow_le_factorial_succ (N : ℕ) : 2 ^ N ≤ (N + 1)! := by
  simpa [Nat.add_comm] using @Nat.factorial_mul_pow_le_factorial 1 N

/-- Pair factor `m + 1` with factor `d - m`. Their product is at least `d`. -/
private theorem pairs (d m : ℕ) (hm : 2 * m ≤ d) :
    d ^ m * Nat.factorial (d - m) ≤ Nat.factorial m * Nat.factorial d := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : d ≤ (m + 1) * (d - m) := by
      have := Nat.mul_le_mul_left m (show 1 ≤ d - m by omega)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [Nat.pow_succ, Nat.factorial_succ, Nat.mul_assoc (m + 1)]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)).trans ?_
    have he : Nat.factorial (d - m) = (d - m) * Nat.factorial (d - (m + 1)) := by
      rw [← Nat.sub_sub, Nat.mul_factorial_pred (by omega)]
    have h' := Nat.mul_le_mul_left (m + 1) (ih (by omega))
    rw [he] at h'
    exact le_trans (le_of_eq (by ring)) h'

/-- The number `d ^ (d / 2)` is at most `d!`. -/
theorem pow_half_le_factorial (d : ℕ) : d ^ (d / 2) ≤ Nat.factorial d := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos (d / 2))
  rw [Nat.mul_comm (Nat.factorial d)]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))) (pairs d _ (by omega))

/-- For `d ≥ 2`, the bit cost of `d` cells with `d+1` choices each is at most
nine times the floor logarithm of `d!`. -/
theorem window_estimate {d : ℕ} (hd : 2 ≤ d) :
    d * Nat.clog 2 (d + 1) ≤ 9 * Nat.log 2 (Nat.factorial d) := by
  have hp : d / 2 * Nat.log 2 d ≤ Nat.log 2 (Nat.factorial d) := by
    apply Nat.le_log_of_pow_le Nat.one_lt_two
    rw [Nat.mul_comm (d / 2), Nat.pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : d ≠ 0)) _).trans
      (pow_half_le_factorial d)
  have hl : Nat.clog 2 (d+1) ≤ 3 * Nat.log 2 d := by
    have := Nat.log_pos Nat.one_lt_two hd
    have : Nat.clog 2 (d+1) ≤ Nat.log 2 d + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self Nat.one_lt_two d)
    omega
  calc
    _ ≤ 3 * (d / 2) * (3 * Nat.log 2 d) := Nat.mul_le_mul (by omega) hl
    _ = 9 * (d / 2 * Nat.log 2 d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 9 hp

/--
The bound `N ! ≤ 2 ^ b` gives `(N / 2) * Nat.log 2 (N / 2) ≤ b`. The division and the logarithm
give natural numbers.
-/
theorem half_mul_log_le_of_factorial_le {N b : ℕ} (h : N ! ≤ 2 ^ b) :
    N / 2 * Nat.log 2 (N / 2) ≤ b := by
  rcases Nat.eq_zero_or_pos (N / 2) with h₀ | h₀
  · simp [h₀]
  refine (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (le_trans ?_ h)
  calc 2 ^ (N / 2 * Nat.log 2 (N / 2))
      = (2 ^ Nat.log 2 (N / 2)) ^ (N / 2) := by rw [Nat.mul_comm, Nat.pow_mul]
    _ ≤ (N / 2 + 1) ^ (N / 2) := Nat.pow_le_pow_left
        (Nat.le_succ_of_le (Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp h₀))) _
    _ ≤ (N / 2)! * (N / 2 + 1) ^ (N / 2) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ (N / 2 + N / 2)! := Nat.factorial_mul_pow_le_factorial
    _ ≤ N ! := Nat.factorial_le (by omega)

/-- For each `c` and `K`, a number `N` exists such that `2 ^ N` is larger than this polynomial
in `N`. -/
theorem exists_pow_lt_two_pow (c K : ℕ) : ∃ N : ℕ, 2 * (2 * (c * (N + 1)) + 2) ^ K + 1 < 2 ^ N := by
  -- A number `s` exists such that `2 ^ s` is larger than a linear function of `s`.
  obtain ⟨s, hs⟩ : ∃ s, (2 * c + 2 + s) * K + 3 ≤ 2 ^ s := by
    obtain ⟨d, hd⟩ : ∃ d, d = (2 * c + 2) * K := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = 2 * K + d + 3 := ⟨_, rfl⟩
    have h₁ : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
    have h₂ : (t + 1) * (t + 1) ≤ 2 ^ (2 * t) := by
      rw [Nat.two_mul, Nat.pow_add]
      exact Nat.mul_le_mul h₁ h₁
    refine ⟨2 * t, le_trans ?_ h₂⟩
    calc (2 * c + 2 + 2 * t) * K + 3 = t * (2 * K) + (d + 3) := by rw [hd]; ring
      _ ≤ t * (2 * K) + t * 1 := by omega
      _ = t * (2 * K + 1) := (Nat.mul_add _ _ _).symm
      _ ≤ (t + 1) * (t + 1) := Nat.mul_le_mul (Nat.le_succ t) (by omega)
  obtain ⟨M, hM⟩ : ∃ M, M + 1 = 2 ^ s := ⟨2 ^ s - 1, Nat.sub_add_cancel Nat.one_le_two_pow⟩
  have hbase : 2 * (c * (M + 1)) + 2 ≤ 2 ^ (2 * c + 2 + s) := by
    have h : 2 * c + 2 ≤ 2 ^ (2 * c + 2) := Nat.lt_two_pow_self.le
    rw [Nat.pow_add, ← hM]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h)
    calc 2 * (c * (M + 1)) + 2 ≤ 2 * (c * (M + 1)) + 2 * (M + 1) := by omega
      _ = (2 * c + 2) * (M + 1) := by ring
  have hpow : (2 * (c * (M + 1)) + 2) ^ K ≤ 2 ^ ((2 * c + 2 + s) * K) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hbase K
  have hone : 1 ≤ 2 ^ ((2 * c + 2 + s) * K) := Nat.one_le_two_pow
  refine ⟨M, ?_⟩
  calc 2 * (2 * (c * (M + 1)) + 2) ^ K + 1
      < 2 ^ ((2 * c + 2 + s) * K + 2) := by rw [Nat.pow_add]; omega
    _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega)

/--
Let each member `e` of the finite set `E` have two different values `a e` and `b e`. For each
`q > 0`, a hash `c` with `q` results exists such that the two values have the same result for at
most `E.card / q` members.
-/
theorem exists_hash {ε : Type*} (E : Finset ε) (a b : ε → ℕ) (hab : ∀ e ∈ E, a e ≠ b e) {q : ℕ}
    (hq : 0 < q) :
    ∃ c : ℕ → Fin q, q * (E.filter fun e => c (a e) = c (b e)).card ≤ E.card := by
  -- Define the hash for one value after the other. The number `n` is the next value.
  have key : ∀ n : ℕ, ∃ c : ℕ → Fin q,
      q * (E.filter fun e => max (a e) (b e) < n ∧ c (a e) = c (b e)).card ≤
        (E.filter fun e => max (a e) (b e) < n).card := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => ⟨0, hq⟩, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      let F := E.filter fun e => max (a e) (b e) = n
      obtain ⟨t, ht⟩ : ∃ t : Fin q,
          q * (F.filter fun e => c (min (a e) (b e)) = t).card ≤ F.card := by
        by_contra hno
        have hlt : ∀ t : Fin q, F.card < q * (F.filter fun e => c (min (a e) (b e)) = t).card :=
          fun t => Nat.lt_of_not_le fun h => hno ⟨t, h⟩
        have hsum : F.card = ∑ t : Fin q, (F.filter fun e => c (min (a e) (b e)) = t).card :=
          Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
        have h := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin q)))
          ⟨⟨0, hq⟩, Finset.mem_univ _⟩ fun t _ => hlt t
        rw [← Finset.mul_sum, ← hsum] at h
        simp at h
      refine ⟨Function.update c n t, ?_⟩
      have h₁ : (E.filter fun e => max (a e) (b e) < n + 1 ∧
          Function.update c n t (a e) = Function.update c n t (b e)).card ≤
            (E.filter fun e => max (a e) (b e) < n ∧ c (a e) = c (b e)).card +
              (F.filter fun e => c (min (a e) (b e)) = t).card := by
        classical
        refine le_trans (Finset.card_le_card fun e he => ?_) (Finset.card_union_le _ _)
        obtain ⟨heE, hlt, heq⟩ := Finset.mem_filter.mp he
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | hmax
        · have ha : a e ≠ n := by omega
          have hb : b e ≠ n := by omega
          rw [Function.update_of_ne ha, Function.update_of_ne hb] at heq
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heE, hlt, heq⟩)
        · refine Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heE, hmax⟩, ?_⟩)
          have hne := hab e heE
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · obtain rfl : b e = n := by omega
            rw [Function.update_self, Function.update_of_ne hne] at heq
            rw [Nat.min_eq_left h.le]
            exact heq
          · obtain rfl : a e = n := by omega
            rw [Function.update_self, Function.update_of_ne hne.symm] at heq
            rw [Nat.min_eq_right h.le]
            exact heq.symm
      have h₂ : (E.filter fun e => max (a e) (b e) < n + 1).card =
          (E.filter fun e => max (a e) (b e) < n).card + F.card := by
        classical
        rw [← Finset.card_union_of_disjoint, ← Finset.filter_or]
        · refine congrArg Finset.card (Finset.filter_congr fun e _ => ?_)
          omega
        · refine Finset.disjoint_filter.mpr fun e _ h h' => ?_
          omega
      calc _ ≤ q * _ := Nat.mul_le_mul_left q h₁
        _ ≤ _ := by rw [Nat.mul_add, h₂]; exact Nat.add_le_add hc ht
  obtain ⟨c, hc⟩ := key (E.sup (fun e => max (a e) (b e)) + 1)
  have hall : ∀ e ∈ E, max (a e) (b e) < E.sup (fun e => max (a e) (b e)) + 1 := fun e he =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun e => max (a e) (b e)) he)
  refine ⟨c, ?_⟩
  rw [Finset.filter_true_of_mem hall] at hc
  refine le_trans (Nat.mul_le_mul_left q (Finset.card_le_card fun e he => ?_)) hc
  obtain ⟨heE, heq⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨heE, hall e heE, heq⟩

end IsolationMonitoring
