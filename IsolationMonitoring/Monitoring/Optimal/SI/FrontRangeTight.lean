module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeBandCode
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeValues

/-!
# Tight bit bounds for the SI front checker at every depth of at least three

For `2 ≤ d` and `1 ≤ K ≤ S` use the grouped ranks. Apart from the window values, the number
of bits in the code is at most 183 times `jointBits d K S`. The letters bound
covers the cost of the values when `3 ≤ d ≤ V`. When `V ≤ d`, the full code at
depth `V` suffices.

`tightBits_all` combines this code with the chain code for `1 ≤ S ≤ K`. It covers
all positive key and session limits and every value limit of at least two. It
compares a code of the states on `SI.Within d K V S` with a lower bound for every
checker correct for SI on all of `Admissible.updateStale d`.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open OnlineChecker

variable {d K V S : ℕ}

/-- If `2 ≤ d` and `1 ≤ K ≤ S`, the code with groups of ranks costs at most
the window term plus 183 times `jointBits d K S` for every value limit. -/
theorem band_estimate (V : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : K ≤ S) :
    bandBits d K V S ≤ K*d * Nat.clog 2 (V+1) + 183 * jointBits d K S := by
  have h := full_estimate hd hk hs
  have hu := Nat.mul_le_mul_left (K*K) (show 3*d+1 ≤ 2*(2*d+1) by omega)
  rw [Nat.mul_left_comm (K*K) 2] at hu
  unfold fullBits at h
  rw [bandBits,Nat.mul_add S]
  omega

/-- When there are at least as many sessions as keys, use the larger of the
value bound and the joint bound, both at the smaller depth. -/
def manyBits (d K V S : ℕ) :=
  max (letterBits (min d V) K V) (jointBits (min d V) K S)

/-- For `3 ≤ d`, `1 ≤ K ≤ S` and `2 ≤ V`, every checker correct for SI on
`Admissible.updateStale d` needs at least `manyBits d K V S` bits on `SI.Within d K V S`. -/
theorem needsBits_many (d K V S : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ K) (hs : K ≤ S) (hv : 2 ≤ V) :
    NeedsBits .si (Admissible.updateStale d) (SI.Within d K V S) (manyBits d K V S) := by
  intro C hc b hh
  have hj := needsBits_values d K V S (by omega) hv hs C hc b hh
  refine max_le ?_ hj
  rcases le_total d V with h | h
  · rw [min_eq_left h]
    exact needsBits_letters d K V S hd h (hk.trans hs) C hc b hh
  · rw [min_eq_right h] at hj ⊢
    have he := (full_estimate hv hk hs).trans (Nat.mul_le_mul_left 61 hj)
    unfold fullBits at he
    unfold letterBits
    omega

/-- For `3 ≤ d`, `1 ≤ K ≤ S` and `2 ≤ V`, the states of the SI front checker on
`SI.Within d K V S` have a code of at most `536 * manyBits d K V S` bits. -/
theorem usesBits_many (d K V S : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ K) (hs : K ≤ S) (hv : 2 ≤ V) :
    (checker ℕ ℕ d).UsesBits (SI.Within d K V S) (536 * manyBits d K V S) := by
  rcases le_total d V with h | h
  · apply (usesBits_bands d K V S).mono_bits
    apply (band_estimate V (show 2 ≤ d by omega) hk hs).trans
    rw [manyBits,min_eq_left h,letterBits]
    omega
  · apply (usesBits_values d K V S).mono_bits
    apply (full_estimate hv hk hs).trans
    rw [manyBits,min_eq_right h]
    omega

/-- Triples `(S,K,V)` with positive session and key limits and at least two values. -/
abbrev RangeLimits := {p : ℕ × ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 2 ≤ p.2.2}

/-- The lower bound for depths of at least three. Use the chain families when
`S ≤ K` and the session and path families when `K < S`. Both include the value bound. -/
def frontLower (d K V S : ℕ) :=
  if S ≤ K then rangeBits d K V S else manyBits d K V S

/-- For `3 ≤ d`, all positive session and key limits and every `V ≥ 2`, the SI front
checker has a code on `SI.Within d K V S` within factor 2160 of `frontLower d K V S`.
Every checker correct for SI on `Admissible.updateStale d` needs at least this lower
bound on the same class. -/
theorem tightBits_all (d : ℕ) (hd : 3 ≤ d) :
    (checker ℕ ℕ d).TightBits .si (Admissible.updateStale d)
      (fun p : RangeLimits => SI.Within d p.val.2.1 p.val.2.2 p.val.1)
      (fun p => frontLower d p.val.2.1 p.val.2.2 p.val.1) 2160 0 := by
  constructor
  · rintro ⟨⟨S,K,V⟩,hs,hk,hv⟩
    change (checker ℕ ℕ d).UsesBits (SI.Within d K V S) (2160 * frontLower d K V S + 0)
    rw [frontLower]
    split
    · exact (tightBits_range d hd).1 ⟨(S,K,V),hs,‹S ≤ K›,hv⟩
    · apply (usesBits_many d K V S hd hk (by omega) hv).mono_bits
      omega
  · rintro ⟨⟨S,K,V⟩,hs,hk,hv⟩
    change NeedsBits .si (Admissible.updateStale d) (SI.Within d K V S) (frontLower d K V S)
    rw [frontLower]
    split
    · exact (tightBits_range d hd).2 ⟨(S,K,V),hs,‹S ≤ K›,hv⟩
    · exact needsBits_many d K V S hd hk (by omega) hv

end IsolationMonitoring.SI.Front
