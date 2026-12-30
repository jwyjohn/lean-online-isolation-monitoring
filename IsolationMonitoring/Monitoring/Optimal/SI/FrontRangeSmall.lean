module

public import IsolationMonitoring.Monitoring.Optimal.LowerBound

/-!
# SI at depths zero and one

At depth zero, `Admissible.updateStale` permits no external read. At most one
arrival writes each key. At depth one each external read returns the latest value.
The shared theorem `Admissible.sat_small` gives SI at both depths. The checker
`Staleness.unitChecker`
accepts all inputs and has a code of zero bits on each class of inputs.
-/

@[expose] public section
