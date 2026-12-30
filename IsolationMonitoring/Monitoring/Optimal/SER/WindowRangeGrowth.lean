module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeOptimal
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeGrowth

/-!
# A common formula for SI and SER window bounds

Assume `2 ≤ d`, `1 ≤ K`, `1 ≤ S` and `2 ≤ V`. For each level the least number
of bits on `SI.Within d K V S` lies between `SI.Front.growth d K V S` divided by
563, rounded up, and 2160 times that formula. These bounds count bits for codes
of reached states. Correctness is on all of `Admissible.updateStale d`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open OnlineChecker
open SI.Front (RangeLimits lowerBits growth growth_bounds)

variable {d K V S : ℕ}

/-- For `2 ≤ d`, `1 ≤ K`, `1 ≤ S` and `2 ≤ V`, the selected SER checker is correct on
`Admissible.updateStale d`. Its states on `SI.Within d K V S` have a code of at most
`2160 * growth d K V S` bits. Each SER checker correct on the full promise needs at
least `(growth d K V S + 562) / 563` bits on that class. -/
theorem growth_spec (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : 2 ≤ V) :
    (rangeChecker d).Monitors .ser (Admissible.updateStale d) ∧
    (rangeChecker d).UsesBits (SI.Within d K V S) (2160 * growth d K V S) ∧
    NeedsBits .ser (Admissible.updateStale d) (SI.Within d K V S)
      ((growth d K V S + 562) / 563) := by
  let p : RangeLimits := ⟨(S,K,V),hs,hk,hv⟩
  obtain ⟨hm,hu,hl⟩ := monitors_tightBits d hd
  obtain ⟨h₁,h₂⟩ := growth_bounds hd hk hs hv
  refine ⟨hm,(hu p).mono_bits (Nat.mul_le_mul_left 2160 h₁),fun C hc b hh => ?_⟩
  have h : lowerBits d K V S ≤ b := hl p C hc b hh
  omega

/-- Assume `2 ≤ d`, `1 ≤ K`, `1 ≤ S` and `2 ≤ V`. For SI and SER the named checkers
are correct on `Admissible.updateStale d`. Each has a code of at most
`2160 * growth d K V S` bits on `SI.Within d K V S`. For each level, every checker
correct on the full promise needs at least `(growth d K V S + 562) / 563` bits
on that class. -/
theorem growth_spec_si_ser (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : 2 ≤ V) :
    ((SI.Front.rangeChecker d).Monitors .si (Admissible.updateStale d) ∧
      (SI.Front.rangeChecker d).UsesBits (SI.Within d K V S) (2160 * growth d K V S) ∧
      NeedsBits .si (Admissible.updateStale d) (SI.Within d K V S)
        ((growth d K V S + 562) / 563)) ∧
    ((rangeChecker d).Monitors .ser (Admissible.updateStale d) ∧
      (rangeChecker d).UsesBits (SI.Within d K V S) (2160 * growth d K V S) ∧
      NeedsBits .ser (Admissible.updateStale d) (SI.Within d K V S)
        ((growth d K V S + 562) / 563)) :=
  ⟨SI.Front.growth_spec hd hk hs hv,growth_spec hd hk hs hv⟩

end IsolationMonitoring.Optimal.SER.Window
