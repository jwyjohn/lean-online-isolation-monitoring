module

public import IsolationMonitoringTest.Staleness
meta import IsolationMonitoringTest.Staleness
meta import IsolationMonitoring

/-!
# Longer inputs for the staleness checker: Read Atomic

The checks compare `Staleness.staleChecker` with `Reference.saturation` after each arrival, for the
level RA. They use four pseudo-random inputs with 24 transactions and six inputs with 20
transactions. The helpers are in `IsolationMonitoringTest/Staleness.lean`.
-/

@[expose] public section

namespace IsolationMonitoring.Staleness

-- each input has arrival staleness 2, and the inputs give the two verdicts
#guard (longInputs 24 2 2 ++ longInputs 20 1 3).all (isStale 2)
#guard (longInputs 24 2 2 ++ longInputs 20 1 3).any fun l => (staleChecker .ra 2).verdictAfter l
#guard (longInputs 24 2 2 ++ longInputs 20 1 3).any fun l => !(staleChecker .ra 2).verdictAfter l

-- the two checkers agree after each arrival
#guard (longInputs 24 2 2).all (agreeAt .ra 2)
#guard (longInputs 20 1 3).all (agreeAt .ra 2)

end IsolationMonitoring.Staleness
