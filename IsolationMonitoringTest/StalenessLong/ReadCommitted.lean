module

public import IsolationMonitoringTest.Staleness
meta import IsolationMonitoringTest.Staleness
meta import IsolationMonitoring

/-!
# Longer inputs for the staleness checker: Read Committed

The checks compare `Staleness.staleChecker` with `Reference.saturation` after each arrival, for the
level RC. They use four pseudo-random inputs with 32 transactions. The helpers are in
`IsolationMonitoringTest/Staleness.lean`.
-/

@[expose] public section

namespace IsolationMonitoring.Staleness

-- each input has arrival staleness 2, and the inputs give the two verdicts
#guard (longInputs 32 2 2).all (isStale 2)
#guard (longInputs 32 2 2).any fun l => (staleChecker .rc 2).verdictAfter l
#guard (longInputs 32 2 2).any fun l => !(staleChecker .rc 2).verdictAfter l

-- the two checkers agree after each arrival
#guard (longInputs 32 2 2).all (agreeAt .rc 2)

end IsolationMonitoring.Staleness
