module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangePairLower

/-!
# Tight bit bounds for SI at depth two

At depth two, the cost per key for the values grows as the logarithm of the
logarithm of the value limit. The proof uses the information that each pair of
values leaves in later states. Combine this cost with the path bounds for few
or many sessions.

`tightBits_pair` compares the size of a code of the states of `pairChecker` on
`SI.Within 2 K V S` with a lower bound for every checker correct for SI on
`Admissible.updateStale 2`. It covers positive key and session limits and every
value limit of at least two.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front.Pair

open OnlineChecker

variable {K V S b : ℕ} {I : Level}

private theorem log_cost (hi : Level.si ≤ I) (hk : 1 ≤ K) (hs : 1 ≤ S) (C : OnlineChecker ℕ ℕ)
    (hc : C.Monitors I (Admissible.updateStale 2)) (hh : C.UsesBits (SI.Within 2 K V S) b) :
    Nat.clog 2 (Nat.clog 2 V+3) ≤ b/K+1+2 + Nat.clog 2 (K+1) + b/K := by
  have hn : b < (b/K+1)*K := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  have hv : V ≤ 2^(2^(b/K+1)*(b+1)) := by
    by_contra! h
    have hu := pair_card_of_le C hi hc hh hs (Nat.two_pow_pos _) h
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

/-- For levels from SI to SER, the one-session bound and the pair count bound
the tag cost by 73 times the code length on `SI.Within 2 K V S`. This requires
`1 ≤ S` and correctness on all of `Admissible.updateStale 2`. -/
theorem tag_cost_of (hi : Level.si ≤ I)
    (few : 1 ≤ K → NeedsBits I (Admissible.updateStale 2) (SI.Within 2 K V 1) (fewBits 2 K 1))
    (hs : 1 ≤ S) (C : OnlineChecker ℕ ℕ)
    (hc : C.Monitors I (Admissible.updateStale 2)) (hh : C.UsesBits (SI.Within 2 K V S) b) :
    K*2 * Nat.clog 2 (Nat.clog 2 V+3) ≤ 73*b := by
  rcases Nat.eq_zero_or_pos K with rfl | hk
  · simp
  have hf := few hk C hc b
    (hh.mono fun _ h => ⟨h.1,h.2.mono hs le_rfl le_rfl⟩)
  have cost := (few_cost (d := 2) le_rfl le_rfl hk).trans (Nat.mul_le_mul_left 69 hf)
  rw [show Nat.clog 2 (2+1) = 2 by decide] at cost
  have h := Nat.mul_le_mul_left (K*2) (log_cost hi hk hs C hc hh)
  have hd := Nat.div_mul_le_self b K
  rw [Nat.mul_comm] at hd
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_right_comm K 2 (b/K)] at cost h
  omega

/-- The cost of the value tags is at most 73 times the bits used on `SI.Within 2 K V S`
by any checker correct for SI on `Admissible.updateStale 2`. This requires
at least one session and a value limit of at least two. -/
theorem tag_cost (hv : 2 ≤ V) (hs : 1 ≤ S) (C : OnlineChecker ℕ ℕ)
    (hc : C.Monitors .si (Admissible.updateStale 2)) (hh : C.UsesBits (SI.Within 2 K V S) b) :
    K*2 * Nat.clog 2 (Nat.clog 2 V+3) ≤ 73*b :=
  tag_cost_of le_rfl (needsBits_few 2 K V 1 le_rfl hv le_rfl) hs C hc hh

/-- Lower bound from the two values per key. -/
def tagBits (K V : ℕ) := (K*2 * Nat.clog 2 (Nat.clog 2 V+3) + 72)/73

/-- A tag cost of at most `73*b` gives the rounded lower bound `tagBits K V ≤ b`. -/
theorem tagBits_le (h : K*2 * Nat.clog 2 (Nat.clog 2 V+3) ≤ 73*b) : tagBits K V ≤ b := by
  unfold tagBits
  omega

/-- With at least two values and one session, every checker correct for SI on
`Admissible.updateStale 2` needs at least `tagBits K V` bits on `SI.Within 2 K V S`. -/
theorem needsBits_tags (K V S : ℕ) (hv : 2 ≤ V) (hs : 1 ≤ S) :
    NeedsBits .si (Admissible.updateStale 2) (SI.Within 2 K V S) (tagBits K V) :=
  fun C hc _ hh => tagBits_le (tag_cost hv hs C hc hh)

/-- Combine the value bound with the path bound for the given session limit. -/
def lowerBits (K V S : ℕ) :=
  max (tagBits K V) (if S ≤ K then fewBits 2 K S else jointBits 2 K S)

private theorem paths_cost (hk : 1 ≤ K) (hs : K ≤ S) :
    (S+3*K)*K + 1 ≤ 61 * jointBits 2 K S := by
  apply le_trans _ (full_estimate (d := 2) le_rfl hk hs)
  unfold fullBits sessionBits
  rw [Nat.add_mul,Nat.mul_assoc 3,Nat.mul_add S]
  omega

/-- For positive key and session limits and at least two values, the code of the
states of `pairChecker` uses at most 1880 times the lower bound on `SI.Within 2 K V S`.
Each comparison checker must be correct for SI on all of `Admissible.updateStale 2`. -/
theorem tightBits_pair :
    pairChecker.TightBits .si (Admissible.updateStale 2)
      (fun p : SI.Within.RangeLimits => SI.Within 2 p.val.2.1 p.val.2.2 p.val.1)
      (fun p => lowerBits p.val.2.1 p.val.2.2 p.val.1) 1880 0 := by
  constructor
  · rintro ⟨⟨S,K,V⟩,hs,hk,hv⟩
    change pairChecker.UsesBits (SI.Within 2 K V S) (1880 * lowerBits K V S+0)
    by_cases h : S ≤ K
    · apply (usesBits_few K V S hs h).mono_bits
      rw [lowerBits,ite_eq_left h,tagBits]
      omega
    · apply (usesBits K V S).mono_bits
      rw [lowerBits,ite_eq_right h,tagBits,pairBits]
      have := paths_cost (K := K) hk (Nat.le_of_not_ge h)
      omega
  · rintro ⟨⟨S,K,V⟩,hs,hk,hv⟩ C hc b hh
    refine max_le (needsBits_tags K V S hv hs C hc b hh) ?_
    change (if S ≤ K then fewBits 2 K S else jointBits 2 K S) ≤ b
    split
    · exact needsBits_few 2 K V S le_rfl hv hs ‹S ≤ K› C hc b hh
    · exact needsBits_joint 2 K V S le_rfl (by omega) hv C hc b hh

end IsolationMonitoring.SI.Front.Pair
