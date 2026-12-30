module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Count sets of edges by the sum of their lengths

Divide a length by `k`. A position gives the initial rank, the remainder
and the quotient. Assign weight `2^(-q)` to a position with quotient `q`.
The sum of the products of weights over all subsets is at most `8^(V*k)`.
This gives a bound of `4*(V*k)` bits when the sum of quotients is at most
`V*k`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.All

private theorem series (n : ℕ) :
    ∏ i ∈ Finset.range n, (1+(1/2 : ℚ)^i) ≤ 8 := by
  have h (m : ℕ) : ∏ i ∈ Finset.range (m+2), (1+(1/2 : ℚ)^i) ≤
      8*(1-2*(1/2 : ℚ)^(m+2)) := by
    induction m with
    | zero => norm_num [Finset.prod_range_succ]
    | succ m ih =>
      rw [show m+1+2 = m+2+1 by omega,Finset.prod_range_succ,pow_succ _ (m+2)]
      have hn : 0 ≤ (1/2 : ℚ)^(m+2) := pow_nonneg (by norm_num) _
      refine (mul_le_mul_of_nonneg_right ih (by linarith :
        0 ≤ 1+(1/2 : ℚ)^(m+2))).trans ?_
      nlinarith [sq_nonneg ((1/2 : ℚ)^(m+2))]
  match n with
  | 0 => norm_num
  | 1 => norm_num [Finset.prod_range_succ]
  | m+2 =>
    exact (h m).trans (by linarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 1/2) (m+2)])

/-- A set of positions gives initial ranks below `V`, remainders below `k`
and quotients below `V`. The sum of the quotients is at most `V*k`. -/
def positionsOfLength (V k : ℕ) :=
  (Finset.univ : Finset ((Fin V × Fin k) × Fin V)).powerset.filter
    fun t => ∑ a ∈ t, a.2.val ≤ V*k

/-- For all `V` and `k`, at most `2^(4*(V*k))` sets of positions have
sum of quotients at most `V*k`. -/
theorem card_positionsOfLength (V k : ℕ) :
    (positionsOfLength V k).card ≤ 2^(4*(V*k)) := by
  let w (a : (Fin V × Fin k) × Fin V) := (1/2 : ℚ)^a.2.val
  have total : ∏ a, (1+w a) ≤ (8 : ℚ)^(V*k) := by
    rw [Fintype.prod_prod_type]
    have h : ∏ q : Fin V, (1+(1/2 : ℚ)^q.val) ≤ 8 := by
      rw [Fin.prod_univ_eq_prod_range (fun i => 1+(1/2 : ℚ)^i)]
      exact series V
    simpa only [w,Finset.prod_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
      using pow_le_pow_left₀ (by
        apply Finset.prod_nonneg
        exact fun i _ => add_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) h (V*k)
  have bound : ((positionsOfLength V k).card : ℚ)*(1/2 : ℚ)^(V*k) ≤ 8^(V*k) := by
    rw [Finset.prod_one_add] at total
    apply le_trans _ total
    calc
      _ = ∑ _ ∈ positionsOfLength V k, (1/2 : ℚ)^(V*k) := by simp
      _ ≤ ∑ t ∈ positionsOfLength V k, ∏ a ∈ t, w a := by
        apply Finset.sum_le_sum
        intro t ht
        dsimp [w]
        rw [Finset.prod_pow_eq_pow_sum]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_filter.mp ht).2
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro t _ _
        exact Finset.prod_nonneg fun _ _ => pow_nonneg (by norm_num) _
  rw [div_pow,one_pow,← div_eq_mul_one_div,div_le_iff₀ (by positivity),← mul_pow] at bound
  rw [pow_mul]
  norm_num at bound ⊢
  exact_mod_cast bound

end IsolationMonitoring.Optimal.CC.Window.All
