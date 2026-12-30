module

public import IsolationMonitoring.Monitoring.Optimal.Bridge
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontExactWindow
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeSmall

/-!
# Admissible continuations at depths zero and one

Compare two inputs in `Admissible.updateStale d`. At depth zero the set of keys
with a writer determines which continuations are admissible.
At depth one a read tests the latest value. An update can also test whether
a value has a writer, even after that value leaves the window.

`OnlineChecker.SameFutures.updateStale_zero_iff` and
`OnlineChecker.SameFutures.updateStale_one_iff` characterize the inputs with
equal admissible continuations. At either depth every common admissible
continuation gives equal SI verdicts, by `OnlineChecker.not_distinguishable_small`.
-/

@[expose] public section
