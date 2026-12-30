module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowCount
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeFew
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangePair
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangePairLower
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangePairTight

/-!
# Tight bit bounds for SER at depth two

For positive key and session limits and a value limit of at least two,
`tightBits_pair` gives factor 1880 and no additive term. It counts bits
for a code of the states reached by `pairChecker` on `SI.Within 2 K V S`.
The lower bound applies to each SER checker correct on `Admissible.updateStale 2`.
It combines the tag cost with the bound for few sessions or the joint bound.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window.Pair

open OnlineChecker
open SI.Front (few_cost fewBits jointBits)
open SI.Front.Pair (tagBits lowerBits)

variable {K V S b : ℕ}

private theorem log_cost (hk : 1 ≤ K) (hs : 1 ≤ S) (C : OnlineChecker ℕ ℕ)
    (hc : C.Monitors .ser (Admissible.updateStale 2)) (hh : C.UsesBits (SI.Within 2 K V S) b) :
    Nat.clog 2 (Nat.clog 2 V+3) ≤ b/K+1+2 + Nat.clog 2 (K+1) + b/K := by
  have hn : b < (b/K+1)*K := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  have hv : V ≤ 2^(2^(b/K+1)*(b+1)) := by
    by_contra! h
    have hu := pair_card C (Level.le_ser .si) hc hh hs (Nat.two_pow_pos _) h
    rw [← Nat.pow_mul] at hu
    exact hn.not_ge ((Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hu)
  have h₁ : b+1 ≤ 2^Nat.clog 2 (K+1) * 2^(b/K) := by
    rw [Nat.mul_comm] at hn
    exact (show b+1 ≤ K*(b/K+1) from hn).trans (by
      have h₂ : K ≤ 2^Nat.clog 2 (K+1) :=
        (Nat.le_succ _).trans (Nat.le_pow_clog Nat.one_lt_two _)
      exact Nat.mul_le_mul h₂ Nat.lt_two_pow_self)
  have h₂ := Nat.clog_le_of_le_pow hv
  have h₃ := Nat.two_pow_pos (b/K+1)
  have h₄ : 0 < 2^(b/K+1)*(b+1) := Nat.mul_pos h₃ (Nat.succ_pos b)
  apply Nat.clog_le_of_le_pow
  rw [Nat.add_assoc (b/K+1+2),Nat.pow_add,Nat.pow_add 2 (Nat.clog ..),
    Nat.pow_add 2 (b/K+1),Nat.mul_right_comm]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁))
  omega

/-- For `2 ≤ V` and `1 ≤ S`, the value tag cost is at most 73 times the bits
in a code of the states reached on `SI.Within 2 K V S` by any checker correct
for SER on `Admissible.updateStale 2`. -/
theorem tag_cost (hv : 2 ≤ V) (hs : 1 ≤ S) (C : OnlineChecker ℕ ℕ)
    (hc : C.Monitors .ser (Admissible.updateStale 2)) (hh : C.UsesBits (SI.Within 2 K V S) b) :
    K*2 * Nat.clog 2 (Nat.clog 2 V+3) ≤ 73*b := by
  rcases Nat.eq_zero_or_pos K with rfl | hk
  · simp
  have hf := needsBits_few 2 K V 1 le_rfl hv le_rfl hk C hc b
    (hh.mono fun _ h => ⟨h.1,h.2.mono hs le_rfl le_rfl⟩)
  have cost := (few_cost (d := 2) le_rfl le_rfl hk).trans (Nat.mul_le_mul_left 69 hf)
  rw [show Nat.clog 2 (2+1) = 2 by decide] at cost
  have h := Nat.mul_le_mul_left (K*2) (log_cost hk hs C hc hh)
  have hd := Nat.div_mul_le_self b K
  rw [Nat.mul_comm] at hd
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_right_comm K 2 (b/K)] at cost h
  omega

/-- For `2 ≤ V` and `1 ≤ S`, every SER checker correct on `Admissible.updateStale 2`
needs at least `tagBits K V` bits on `SI.Within 2 K V S`. -/
theorem needsBits_tags (K V S : ℕ) (hv : 2 ≤ V) (hs : 1 ≤ S) :
    NeedsBits .ser (Admissible.updateStale 2) (SI.Within 2 K V S) (tagBits K V) := by
  intro C hc b hh
  have := tag_cost hv hs C hc hh
  unfold tagBits
  omega

/-- For `1 ≤ K`, `1 ≤ S` and `2 ≤ V`, a code for the states of `pairChecker` on
`SI.Within 2 K V S` uses at most 1880 times the lower bound for each checker
correct for SER on `Admissible.updateStale 2`. -/
theorem tightBits_pair :
    pairChecker.TightBits .ser (Admissible.updateStale 2)
      (fun p : {p : ℕ × ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 2 ≤ p.2.2} =>
        SI.Within 2 p.val.2.1 p.val.2.2 p.val.1)
      (fun p => lowerBits p.val.2.1 p.val.2.2 p.val.1) 1880 0 := by
  refine ⟨fun p => usesBits_of_pair (SI.Front.Pair.tightBits_pair.1 p),?_⟩
  rintro ⟨⟨S,K,V⟩,hs,hk,hv⟩ C hc b hh
  refine max_le (needsBits_tags K V S hv hs C hc b hh) ?_
  change (if S ≤ K then fewBits 2 K S else jointBits 2 K S) ≤ b
  split
  · exact needsBits_few 2 K V S le_rfl hv hs ‹S ≤ K› C hc b hh
  · exact needsBits_joint 2 K V S le_rfl (by omega) hv C hc b hh

end IsolationMonitoring.Optimal.SER.Window.Pair
