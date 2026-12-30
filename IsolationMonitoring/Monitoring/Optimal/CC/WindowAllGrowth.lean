module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllLower

/-!
# A sum of costs for CC windows

Replace the maximum in the lower bound by a sum. Use a value name, a key
and one bit per session up to the key limit for each live position.
Add the terms for joint writes, reader choices, subsets, tags and sessions.
`growth_bounds` compares the sum with the joint lower bound for `d,V ≥ 2`
and positive key and session limits. The factor is 196.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.All

open Few

variable {d K V S : ℕ}

/-- The sum of the costs of values, keys and paths at depth `D = min d V`.
The last seven terms count current and saved prefixes and subsets, target choices, key tags
and a choice of one version in each session after the first. -/
def growth (d K V S : ℕ) :=
  let D := min d V
  K*D*Nat.clog 2 (V+1) + K*D*Nat.clog 2 (K+1) + K*D*min S K +
    writeBits D K V + readerBits K V S + roundBits D K V S + subsetBits D K S +
    bandBits D K S + targetBits D K V S + valueTags D K V S + (S-1)*Nat.log 2 D

/-- At `d ≥ 2` with positive `K,S`, the joint lower bound at `d` pays for
the value, key and session terms within factors 134, 18 and 36, respectively.
It includes the joint write and reader bounds. -/
theorem costs (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : 1 ≤ S) :
    K*d*Nat.clog 2 (V+1) ≤ 134*lowerAt d K V S ∧
    K*d*Nat.clog 2 (K+1) ≤ 18*lowerAt d K V S ∧
    K*d*min S K ≤ 36*lowerAt d K V S ∧
    writeBits d K V ≤ lowerAt d K V S ∧ readerBits K V S ≤ lowerAt d K V S := by
  obtain ⟨_,hkey,hses⟩ := few_cost hd (le_min hs hk) (min_le_right _ _)
  unfold lowerAt rangeBits nameBits
  omega

private theorem base (hv : d ≤ V) :
    rangeBits d K V S ≤ K*d*Nat.clog 2 (V+1) + K*d*Nat.clog 2 (K+1) +
      K*d*S + writeBits d K V := by
  have ha : K*Nat.log 2 (Nat.factorial d) ≤ K*d*Nat.clog 2 (V+1) := by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply (Nat.log_le_clog 2 _).trans
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm d,Nat.pow_mul]
    exact (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left
      ((hv.trans (Nat.le_succ _)).trans (Nat.le_pow_clog Nat.one_lt_two _)) d)
  have hb : (d-1)*(K/2)*Nat.log 2 (K/2+1) ≤ K*d*Nat.clog 2 (K+1) := by
    rw [Nat.mul_comm (d-1)]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
      ((Nat.log_mono_right (by omega)).trans (Nat.log_le_clog _ _))
  have hc : (K/S)*(d-1)*(S/2)^2 ≤ K*d*S := by
    calc
      _ ≤ (K/S)*d*S^2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
        (Nat.pow_le_pow_left (by omega) _)
      _ = (K/S*S)*d*S := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self K S))
  unfold rangeBits fewBits nameBits
  omega

/-- For `d,V ≥ 2` and positive `K,S`, the sum of costs lies between the joint
lower bound and 196 times that bound. -/
theorem growth_bounds (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : 2 ≤ V) :
    lowerBits d K V S ≤ growth d K V S ∧ growth d K V S ≤ 196*lowerBits d K V S := by
  let D := min d V
  have ht : valueTags D K V S ≤ tagBound D K V S ∧
      tagBound D K V S ≤ valueTags D K V S + K*D*Nat.clog 2 (V+1) := by
    unfold tagBound
    split
    · unfold valueBits
      omega
    · omega
  obtain ⟨ha,hb,hc,hw,hr⟩ := costs (V := V) (le_min hd hv) hk hs
  have h := base (K := K) (S := min S K) (min_le_right d V)
  have hm : max (subsetBits D K S) (max (roundBits D K V S)
      (max (bandBits D K S) (max (targetBits D K V S)
        (max (tagBound D K V S) ((S-1)*Nat.log 2 D))))) ≤ lowerAt D K V S :=
    (le_max_right _ _).trans (le_max_right _ _)
  unfold D at ht hm
  simp only [growth,lowerBits]
  constructor
  · unfold lowerAt
    omega
  · omega

end IsolationMonitoring.Optimal.CC.Window.All
