module

public import IsolationMonitoringTest.Staleness
meta import IsolationMonitoringTest.Staleness
meta import IsolationMonitoring

/-!
# Longer inputs for the staleness checker: Causal Consistency

The checks compare `Staleness.staleChecker` with `Reference.saturation` after each arrival, for the
level CC. They use two pseudo-random inputs with 24 transactions and six inputs with 20
transactions. The helpers are in `IsolationMonitoringTest/Staleness.lean`.
-/

@[expose] public section

namespace IsolationMonitoring.Staleness

-- each input has arrival staleness 2, and the inputs give the two verdicts
#guard (longInputs 24 2 1 ++ longInputs 20 1 3).all (isStale 2)
#guard (longInputs 24 2 1 ++ longInputs 20 1 3).any fun l => (staleChecker .cc 2).verdictAfter l
#guard (longInputs 24 2 1 ++ longInputs 20 1 3).any fun l => !(staleChecker .cc 2).verdictAfter l

-- the two checkers agree after each arrival
#guard (longInputs 24 2 1).all (agreeAt .cc 2)
#guard (longInputs 20 1 3).all (agreeAt .cc 2)

end IsolationMonitoring.Staleness
