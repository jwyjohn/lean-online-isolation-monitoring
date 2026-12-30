module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangePairTight
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeTight
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeOptimal

/-!
# A SER checker for all window sizes of at least two

At depth two the checker uses bit tests. At greater depths it stores value
names in the windows. For positive session and key limits and a value limit
of at least two, the code of the reached states uses at most 2160 times the
lower bound for all SER checkers correct on `Admissible.updateStale d`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open OnlineChecker
open SI.Front (RangeLimits lowerBits)

/-- Use the SER checker with bit tests at depth two and the window checker otherwise. -/
def rangeChecker (d : ℕ) : OnlineChecker ℕ ℕ :=
  if d = 2 then Pair.pairChecker else checker d

/-- Decide equality of the states of the selected SER checker. -/
instance (d : ℕ) : DecidableEq (rangeChecker d).State := by
  unfold rangeChecker
  split <;> infer_instance

/-- For each `2 ≤ d`, the selected checker is correct for SER on `Admissible.updateStale d`.
For `1 ≤ S`, `1 ≤ K` and `2 ≤ V`, it has a code of at most `2160 * lowerBits d K V S`
bits on `SI.Within d K V S`. Each SER checker correct on the full promise needs
at least `lowerBits d K V S` bits on that class. -/
theorem monitors_tightBits (d : ℕ) (hd : 2 ≤ d) :
    (rangeChecker d).Monitors .ser (Admissible.updateStale d) ∧
      (rangeChecker d).TightBits .ser (Admissible.updateStale d)
        (fun p : RangeLimits => SI.Within d p.val.2.1 p.val.2.2 p.val.1)
        (fun p => lowerBits d p.val.2.1 p.val.2.2 p.val.1) 2160 0 := by
  rcases eq_or_lt_of_le hd with rfl | h
  · simp only [rangeChecker,lowerBits,ite_true]
    refine ⟨Pair.monitors,fun p => (Pair.tightBits_pair.1 p).mono_bits ?_,Pair.tightBits_pair.2⟩
    exact Nat.mul_le_mul_right _ (show 1880 ≤ 2160 by decide)
  · simp only [rangeChecker,lowerBits,ite_eq_right h.ne']
    exact ⟨monitors d,tightBits_all d h⟩

end IsolationMonitoring.Optimal.SER.Window
