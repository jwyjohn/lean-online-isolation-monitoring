module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeOptimal

/-!
# Growth of the number of bits for SI

Let `D = min d V`. The term `pathCost D K S` accounts for the paths. It includes
the cost of the key order, paths within groups of keys, the times of reads and
the session records. It uses no value limit other than the cap on the depth.

The value term `nameCost d K V` grows as `K` times the double logarithm of `V`
at depth two. Above depth two it grows as `K * D` times the logarithm of `V`.
All logarithms have base two.

`growth_bounds` compares the sum of the two terms with `lowerBits` for every
`d ≥ 2`, `K ≥ 1`, `S ≥ 1` and `V ≥ 2`. The theorem `growth_spec` bounds the cost
of a code on `SI.Within d K V S` from both sides. Comparison checkers must be
correct for SI on all of `Admissible.updateStale d`.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open OnlineChecker

variable {d K V S b : ℕ}

/-- The path terms at effective depth `D`. The third term is zero for `K < S`. -/
def pathCost (D K S : ℕ) :=
  K*D * Nat.clog 2 (K+1) + K*D * min K S +
    K*S * Nat.log 2 (K/S+1) + S*(K + Nat.log 2 D)

/-- Bits for the tags at depth two or for the values at a larger depth.
Each key has at most `min d V` entries. -/
def nameCost (d K V : ℕ) :=
  K * min d V * (if d = 2 then Nat.clog 2 (Nat.clog 2 V+3) else Nat.clog 2 (V+1))

/-- The sum of the path and value terms. -/
def growth (d K V S : ℕ) := pathCost (min d V) K S + nameCost d K V

private theorem log_half (K S : ℕ) :
    Nat.log 2 (K/S+1) ≤ Nat.log 2 (K/(2*S)+1) + 1 := by
  rw [Nat.mul_comm 2 S, ← Nat.div_div_eq_div_mul, ← Nat.sub_le_iff_le_add, ← Nat.log_div_base]
  exact Nat.log_mono_right (by omega)

private theorem cost_few (hd : 2 ≤ d) (hs : 1 ≤ S) (hk : S ≤ K) :
    pathCost d K S ≤ 210 * fewBits d K S := by
  have h := few_cost hd hs hk
  rw [Nat.mul_add,Nat.mul_add] at h
  have h₁ : K*S*2 ≤ K*d*S := by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right S (Nat.mul_le_mul_left K hd)
  have h₂ : S * Nat.log 2 d ≤ K*d * Nat.clog 2 (d+1) := by
    have he : K ≤ K*d := by simpa using Nat.mul_le_mul_left K (show 1 ≤ d by omega)
    exact Nat.mul_le_mul (hk.trans he)
      ((Nat.log_mono_right (Nat.le_succ d)).trans (Nat.log_le_clog _ _))
  have h₃ : K*S * Nat.log 2 (K/(2*S)+1) ≤ 3 * fewBits d K S := by
    by_cases hK : K = 1
    · simp [Nat.div_eq_of_lt (show K < 2*S by omega)]
    have hg : S*(K/2)*Nat.log 2 (K/(2*S)+1) ≤ fewBits d K S :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    calc
      _ ≤ 3*(K/2)*S * Nat.log 2 (K/(2*S)+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = 3 * (S*(K/2)*Nat.log 2 (K/(2*S)+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 3 hg
  have h₄ := Nat.mul_le_mul_left (K*S) (log_half K S)
  rw [Nat.mul_add] at h₄
  rw [pathCost,min_eq_right hk,Nat.mul_add S,Nat.mul_comm S K]
  omega

private theorem cost_many (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : K < S) :
    pathCost d K S ≤ 61 * jointBits d K S := by
  have hm (n : ℕ) : n ≤ K*n := by simpa using Nat.mul_le_mul_right n hk
  have hc : d ≤ K*(K*(d-1))+1 := by
    have := (hm (d-1)).trans (hm _)
    omega
  have h₁ := Nat.mul_le_mul_left S (Nat.add_le_add_left
    ((Nat.log_mono_right hc).trans (Nat.log_le_clog 2 _)) K)
  have h₂ : K*d * Nat.clog 2 (K+1) + K*d*K ≤ K*K*(2*d+1) := by
    calc
      _ ≤ K*d*K + K*d*K := Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow Nat.lt_two_pow_self)) _
      _ = K*K*(2*d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)
  apply le_trans _ (full_estimate hd hk hs.le)
  rw [pathCost,min_eq_left hs.le,Nat.div_eq_of_lt hs,Nat.zero_add,Nat.log_one_right,
    Nat.mul_zero,Nat.add_zero]
  unfold fullBits sessionBits
  omega

private theorem order_cost (hv : 2 ≤ V) :
    K * Nat.log 2 (Nat.factorial (min d V)) ≤ nameCost d K V := by
  by_cases h : d = 2
  · rw [nameCost,ite_eq_left h,h,min_eq_left hv,show Nat.log 2 (Nat.factorial 2) = 1 by decide]
    have hp : 1 ≤ Nat.clog 2 (Nat.clog 2 V + 3) :=
      le_trans (Nat.log_pos Nat.one_lt_two (by omega)) (Nat.log_le_clog _ _)
    have := Nat.mul_le_mul_left (K*2) hp
    omega
  · let D := min d V
    rw [nameCost,ite_eq_right h,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply (Nat.log_le_clog 2 _).trans
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm D,Nat.pow_mul]
    exact (Nat.factorial_le_pow D).trans (Nat.pow_le_pow_left
      ((show D ≤ V+1 by unfold D; omega).trans (Nat.le_pow_clog Nat.one_lt_two _)) D)

private theorem few_le (hs : S ≤ K) (hn : K * Nat.log 2 (Nat.factorial d) ≤ b) :
    fewBits d K S ≤ pathCost d K S + b := by
  have ht : (d-1)*(K/2)*Nat.log 2 (K/2+1) ≤ K*d * Nat.clog 2 (K+1) := by
    rw [Nat.mul_comm (d-1)]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
      ((Nat.log_mono_right (by omega)).trans (Nat.log_le_clog _ _))
  have hb : (K/S)*(d-1)*(S/2)^2 ≤ K*d*S := by
    calc
      _ ≤ (K/S)*d*S^2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
        (Nat.pow_le_pow_left (by omega) _)
      _ = (K/S*S)*d*S := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self K S))
  have hg : S*(K/2)*Nat.log 2 (K/(2*S)+1) ≤ K*S * Nat.log 2 (K/S+1) := by
    rw [Nat.mul_comm S (K/2),Nat.mul_comm 2 S,← Nat.div_div_eq_div_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
      (Nat.log_mono_right (Nat.succ_le_succ (Nat.div_le_self _ _)))
  rw [fewBits,pathCost,min_eq_right hs]
  omega

private theorem joint_le (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : K ≤ S)
    (hn : K * Nat.log 2 (Nat.factorial d) ≤ b) :
    jointBits d K S ≤ pathCost d K S + b := by
  have ht := Nat.mul_le_mul (Nat.sub_le S 1) (sessionRate_bounds (by omega : 1 ≤ d) hk).2
  have hb : (d-1)*(K/2)^2 ≤ K*d*K := by
    rw [Nat.pow_two,← Nat.mul_assoc,Nat.mul_comm (d-1)]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  rw [jointBits,pathCost,min_eq_left hs]
  omega

/-- For `d ≥ 2`, `K ≥ 1`, `S ≥ 1` and `V ≥ 2`, the sum of the value and path terms
lies between the lower bound and 563 times that bound. -/
theorem growth_bounds (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : 2 ≤ V) :
    lowerBits d K V S ≤ growth d K V S ∧ growth d K V S ≤ 563 * lowerBits d K V S := by
  let D := min d V
  let T := if S ≤ K then fewBits D K S else jointBits D K S
  let U := if d = 2 then Pair.tagBits K V else letterBits D K V
  have he : lowerBits d K V S = max U T := by
    by_cases h : d = 2
    · simp [lowerBits,U,T,h,Pair.lowerBits,D,min_eq_left hv]
    · by_cases hp : S ≤ K <;>
        simp [lowerBits,U,T,h,frontLower,rangeBits,manyBits,D,hp]
  have hu : U ≤ nameCost d K V ∧ nameCost d K V ≤ 353 * U := by
    by_cases h : d = 2
    · simp only [U,nameCost,h,ite_true,min_eq_left hv,Pair.tagBits]
      omega
    · simp only [U,nameCost,ite_eq_right h,letterBits,D]
      omega
  have hl := order_cost (d := d) (K := K) hv
  have ht : T ≤ growth d K V S ∧ pathCost D K S ≤ 210 * T := by
    unfold T
    split
    next h => exact ⟨few_le h hl,cost_few (le_min hd hv) hs h⟩
    next h =>
      have h' : K < S := lt_of_not_ge h
      exact ⟨joint_le (le_min hd hv) hk h'.le hl,(cost_many (le_min hd hv) hk h').trans
        (Nat.mul_le_mul_right _ (by decide))⟩
  rw [he]
  change T ≤ pathCost D K S + nameCost d K V ∧ _ at ht
  change max U T ≤ pathCost D K S + nameCost d K V ∧
    pathCost D K S + nameCost d K V ≤ 563 * max U T
  omega

/-- For `d,V ≥ 2` and positive key and session limits, convert the factor 2160
comparison with `lowerBits` to bounds in terms of `growth`. The lower bound on
`SI.Within d K V S` covers every checker correct for `I` on `updateStale d`. -/
theorem growth_spec_of {C : OnlineChecker ℕ ℕ} {I : Level} (hd : 2 ≤ d)
    (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : 2 ≤ V)
    (h : C.Monitors I (Admissible.updateStale d) ∧ C.TightBits I (Admissible.updateStale d)
      (fun p : SI.Within.RangeLimits => SI.Within d p.val.2.1 p.val.2.2 p.val.1)
      (fun p => lowerBits d p.val.2.1 p.val.2.2 p.val.1) 2160 0) :
    C.Monitors I (Admissible.updateStale d) ∧
    C.UsesBits (SI.Within d K V S) (2160 * growth d K V S) ∧
    NeedsBits I (Admissible.updateStale d) (SI.Within d K V S) ((growth d K V S+562)/563) := by
  let p : SI.Within.RangeLimits := ⟨(S,K,V),hs,hk,hv⟩
  obtain ⟨hm,hu,hl⟩ := h
  obtain ⟨h₁,h₂⟩ := growth_bounds hd hk hs hv
  refine ⟨hm,(hu p).mono_bits (Nat.mul_le_mul_left 2160 h₁),fun C hc b hh => ?_⟩
  have h : lowerBits d K V S ≤ b := hl p C hc b hh
  omega

/-- For every `d ≥ 2`, `K ≥ 1`, `S ≥ 1` and `V ≥ 2`, the selected checker is correct
for SI on `Admissible.updateStale d`. Its states on `SI.Within d K V S` have a code
of at most 2160 times the growth formula in bits. Every checker correct for SI
on the full promise needs at least the formula divided by 563, rounded up. -/
theorem growth_spec (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : 2 ≤ V) :
    (rangeChecker d).Monitors .si (Admissible.updateStale d) ∧
    (rangeChecker d).UsesBits (SI.Within d K V S) (2160 * growth d K V S) ∧
    NeedsBits .si (Admissible.updateStale d) (SI.Within d K V S) ((growth d K V S+562)/563) :=
  growth_spec_of hd hk hs hv (monitors_tightBits d hd)

end IsolationMonitoring.SI.Front
