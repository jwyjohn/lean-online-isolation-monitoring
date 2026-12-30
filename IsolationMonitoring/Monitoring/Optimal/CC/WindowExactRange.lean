module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllOptimal
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactCompare

/-!
# A range of CC comparisons at depth two

Assume `33 ≤ K ≤ S`, with `40 ≤ K` or `K < S`, and `2 ≤ V ≤ 6*K+1`.
The labels of admissible continuations cost at most seven times the subset bound.
The labels of ordered windows cost at most the subset bound.
The comparisons of query states with states of any correct checker then
give factors of eight and two on `All.Within 2 K V S`.

This range includes `V = 6*K+1`, `S = K` for all `K ≥ 51`.
These limits lie outside `All.Covered`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open OnlineChecker

variable {K V S b : ℕ}

private theorem power (n : ℕ) (h : 9 ≤ n) : 12 * n + 140 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : 9 ≤ n
    · rw [Nat.pow_succ]
      have := ih hn
      omega
    obtain rfl : n = 8 := by omega
    decide

private theorem log_limit (hk : 33 ≤ K) (hv : V ≤ 6 * K + 1) :
    2 * Nat.clog 2 (V + 1) ≤ K - 15 ∧
      (40 ≤ K → 2 * Nat.clog 2 (V + 1) ≤ K - 22) := by
  have bound (n : ℕ) (h : 9 ≤ n) (ht : K ≤ 2 * n + 23) : Nat.clog 2 (V + 1) ≤ n :=
    Nat.clog_le_of_le_pow (le_trans (by omega) (power n h))
  constructor
  · have := bound ((K - 15) / 2) (by omega) (by omega)
    omega
  intro he
  have := bound ((K - 22) / 2) (by omega) (by omega)
  omega

private theorem subset (hk : 33 ≤ K) (hs : K ≤ S) {t : ℕ}
    (ht : t + 1 ≤ K) (hu : t + 1 ≤ S - 2) : K * t ≤ All.subsetBits 2 K S := by
  rw [All.subsetBits, min_eq_left (by omega : K / 2 ≤ S / 2)]
  calc
    K * t = (K - 1 + 1) * t := by rw [Nat.sub_add_cancel (by omega : 1 ≤ K)]
    _ ≤ (K - 1) * (t + 1) := by rw [Nat.succ_mul, Nat.mul_succ]; omega
    _ ≤ _ := Nat.mul_le_mul (by omega) hu

/-- At depth two take `33 ≤ K ≤ S`, with `40 ≤ K` or `K < S`, and `2 ≤ V ≤ 6*K+1`.
The cost of the futures labels is at most seven times the joint lower bound.
The cost of the ordered windows is at most the joint lower bound. -/
theorem label_costs_two (hk : 33 ≤ K) (hs : K ≤ S) (he : 40 ≤ K ∨ K < S)
    (hv : 2 ≤ V) (hu : V ≤ 6 * K + 1) :
    Query.futuresBits 2 K V ≤ 7 * All.lowerBits 2 K V S ∧
    Query.windowBits 2 K V ≤ All.lowerBits 2 K V S := by
  let t := min (K - 2) (S - 3)
  have h : K * t ≤ All.lowerBits 2 K V S := by
    have h₀ := subset hk hs (t := t) (by unfold t; omega) (by unfold t; omega)
    rw [All.lowerBits, min_eq_left hv, All.lowerAt]
    exact h₀.trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  obtain ⟨h₁,h₂⟩ := log_limit hk hu
  have hf : V + 2 * Nat.clog 2 (V + 1) ≤ 7 * t := by
    unfold t
    rcases he with h | h
    · have := h₂ h
      omega
    omega
  rw [Query.futuresBits, Query.windowBits, min_eq_left hv, Nat.mul_assoc, ← Nat.mul_add]
  constructor
  · refine (Nat.mul_le_mul_left K hf).trans ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left 7 h
  exact (Nat.mul_le_mul_left K (show 2 * Nat.clog 2 (V + 1) ≤ t by unfold t; omega)).trans h

/-- At depth two take `33 ≤ K ≤ S`, with `40 ≤ K` or `K < S`, and `2 ≤ V ≤ 6*K+1`.
If `C` monitors CC on all of `Admissible.stale 2` and uses `b` bits on
`All.Within 2 K V S`, the query checker uses at most `2*b` bits there. -/
theorem usesBits_query_two {C : OnlineChecker ℕ ℕ}
    (hk : 33 ≤ K) (hs : K ≤ S) (he : 40 ≤ K ∨ K < S) (hv : 2 ≤ V) (hu : V ≤ 6 * K + 1)
    (hm : C.Monitors .cc (Admissible.stale 2)) (hb : C.UsesBits (All.Within 2 K V S) b) :
    (queryChecker 2).UsesBits (All.Within 2 K V S) (2 * b) := by
  apply usesBits_query_window_factor (M := 1) le_rfl (by omega) hv (by omega) _ hm hb
  rw [Nat.one_mul]
  exact (label_costs_two hk hs he hv hu).2

/-- For every `K ≥ 51`, depth two with `K` sessions and value limit `6*K+1`
lies outside the union of the six ranges in `All.Covered`. -/
theorem outside_two (hk : 51 ≤ K) : ¬ All.Covered 2 K (6 * K + 1) K := by
  have hl := (log_limit (by omega : 33 ≤ K) (le_refl (6 * K + 1))).1
  have h₁ : K ≤ K * K := Nat.le_mul_of_pos_right _ (by omega)
  have h₂ : 2 * (K / 3) ≤ (K / 3) * (K / 3) := Nat.mul_le_mul_right _ (by omega)
  unfold All.Covered valueWriters Tags.reserve active
  simp only [Nat.reduceSub, Nat.mul_one, min_eq_right (by omega : K / 3 ≤ 6 * K + 1)]
  omega

end IsolationMonitoring.Optimal.CC.Window
