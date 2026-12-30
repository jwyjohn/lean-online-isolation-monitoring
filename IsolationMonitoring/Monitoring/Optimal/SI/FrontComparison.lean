module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeAll
public import IsolationMonitoring.Monitoring.Optimal.Comparison

/-!
# Direct comparisons for the SI front checker

`withinFactor_all` compares the all-depth SI front checker with every checker
that monitors SI on `Admissible.updateStale d` on its `RangeLimits` family.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open OnlineChecker

/-- The all-depth SI front checker compares directly with every checker that
monitors SI on `Admissible.updateStale d`, on its `RangeLimits` family. -/
theorem withinFactor_all (d : ℕ) :
    (allDepthChecker d).WithinFactor .si (Admissible.updateStale d)
      (fun p : RangeLimits => SI.Within d p.val.2.1 p.val.2.2 p.val.1) 2160 0 :=
  (monitors_tightBits_all d).2.withinFactor

end IsolationMonitoring.SI.Front
