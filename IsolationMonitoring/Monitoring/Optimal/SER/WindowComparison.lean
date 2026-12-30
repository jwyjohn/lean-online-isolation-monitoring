module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeAll
public import IsolationMonitoring.Monitoring.Optimal.Comparison

/-!
# Direct comparisons for the SER window checker

`withinFactor_all` compares the all-depth SER window checker with every checker
that monitors SER on `Admissible.updateStale d` on its `RangeLimits` family.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open OnlineChecker

/-- The all-depth SER window checker compares directly with every checker that
monitors SER on `Admissible.updateStale d`, on its `RangeLimits` family. -/
theorem withinFactor_all (d : ℕ) :
    (allDepthChecker d).WithinFactor .ser (Admissible.updateStale d)
      (fun p : SI.Front.RangeLimits => SI.Within d p.val.2.1 p.val.2.2 p.val.1) 2160 0 :=
  (monitors_tightBits_all d).2.withinFactor

end IsolationMonitoring.Optimal.SER.Window
