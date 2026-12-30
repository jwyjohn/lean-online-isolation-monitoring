module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Checks of the lag-state counterexample

The examples check the two admissible inputs, their equal future classes, the lag-state
difference and the failure of relative exactness.
-/

namespace IsolationMonitoring.Optimal.Blind.ExactLimit

open IsolationMonitoring
open IsolationMonitoring.OnlineChecker

#guard decide (Admissible.stale 2 mid)
#guard decide (Admissible.stale 2 right)

example : Admissible.stale 2 mid := mid_stale 2

example : Admissible.stale 2 right := right_stale (by decide)

example : SameFutures (Admissible.stale 2) mid right := same_futures (by decide)

example :
    (Optimal.Blind.Lag.checker 2 .si).run mid ≠
      (Optimal.Blind.Lag.checker 2 .si).run right := lag_run_ne (by decide) .si

example : ¬ Distinguishable .si (Admissible.stale 2) mid right :=
  not_distinguishable (by decide)

example :
    ¬ (Optimal.Blind.Lag.checker 2 .si).ExactRel .si (Admissible.stale 2)
      (Admissible.stale 2) := not_exactRel (by decide) (by decide)

example :
    ¬ (Optimal.Blind.Lag.checker 2 .ser).Exact .ser (Admissible.stale 2)
      (Admissible.stale 2) := not_exact (by decide) (by decide)

end IsolationMonitoring.Optimal.Blind.ExactLimit
