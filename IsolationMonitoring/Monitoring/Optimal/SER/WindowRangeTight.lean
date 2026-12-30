module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowCount
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeValues
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeTight

/-!
# SER window bounds for all positive key and session limits

The expansion transfers the SI code with groups of ranks to the SER window
checker. Only the window term of this code depends on the value limit.
For `3 ≤ d`, `1 ≤ K ≤ S` and `2 ≤ V`, the factor is 536.

For `3 ≤ d`, `1 ≤ K`, `1 ≤ S` and `2 ≤ V`, `tightBits_all` gives factor 2160
and no additive term. The bounds count bits for codes of the states reached
on `SI.Within d K V S`. The lower bounds apply to every SER checker correct
on all of `Admissible.updateStale d`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open OnlineChecker
open SI.Front (bandBits manyBits full_estimate fullBits letterBits RangeLimits frontLower)

/-- For all limits, the SER window states reached on `SI.Within d K V S` have
an injective code of at most `bandBits d K V S` bits. -/
theorem usesBits_bands (d K V S : ℕ) :
    (checker d).UsesBits (SI.Within d K V S) (bandBits d K V S) :=
  usesBits_of_front (SI.Front.usesBits_bands d K V S)

/-- Assume `3 ≤ d`, `1 ≤ K ≤ S` and `2 ≤ V`. Each SER checker correct on
`Admissible.updateStale d` needs at least `manyBits d K V S` bits on `SI.Within d K V S`. -/
theorem needsBits_many (d K V S : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ K) (hs : K ≤ S) (hv : 2 ≤ V) :
    NeedsBits .ser (Admissible.updateStale d) (SI.Within d K V S) (manyBits d K V S) := by
  intro C hc b hb
  have hj := needsBits_values d K V S (by omega) hv hs C hc b hb
  refine max_le ?_ hj
  rcases le_total d V with h | h
  · rw [min_eq_left h]
    exact needsBits_letters d K V S hd h (hk.trans hs) C hc b hb
  · rw [min_eq_right h] at hj ⊢
    have he := (full_estimate hv hk hs).trans (Nat.mul_le_mul_left 61 hj)
    unfold fullBits at he
    unfold letterBits
    omega

/-- Assume `3 ≤ d`, `1 ≤ K ≤ S` and `2 ≤ V`. The SER window states reached on
`SI.Within d K V S` have a code of at most `536 * manyBits d K V S` bits. -/
theorem usesBits_many (d K V S : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ K) (hs : K ≤ S) (hv : 2 ≤ V) :
    (checker d).UsesBits (SI.Within d K V S) (536 * manyBits d K V S) :=
  usesBits_of_front (SI.Front.usesBits_many d K V S hd hk hs hv)

/-- Assume `3 ≤ d`, `1 ≤ K`, `1 ≤ S` and `2 ≤ V`. On `SI.Within d K V S` the SER
window checker has a code of at most `2160 * frontLower d K V S` bits.
Every SER checker correct on `Admissible.updateStale d` needs at least
`frontLower d K V S` bits on this class. -/
theorem tightBits_all (d : ℕ) (hd : 3 ≤ d) :
    (checker d).TightBits .ser (Admissible.updateStale d)
      (fun p : RangeLimits => SI.Within d p.val.2.1 p.val.2.2 p.val.1)
      (fun p => frontLower d p.val.2.1 p.val.2.2 p.val.1) 2160 0 := by
  refine ⟨fun p => usesBits_of_front ((SI.Front.tightBits_all d hd).1 p), ?_⟩
  rintro ⟨⟨S,K,V⟩,hs,hk,hv⟩
  change NeedsBits .ser (Admissible.updateStale d) (SI.Within d K V S) (frontLower d K V S)
  rw [frontLower]
  split
  · exact (tightBits_range d hd).2 ⟨(S,K,V),hs,‹S ≤ K›,hv⟩
  · exact needsBits_many d K V S hd hk (by omega) hv

end IsolationMonitoring.Optimal.SER.Window
