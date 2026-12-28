module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Executable checks

Each `#guard` command runs an executable definition of the framework and compares the result
with the expected value. A wrong result makes `lake test` fail.

* `verdicts` and `weakVerdicts` give the search and saturation results on example histories.
* `linearAlg` and `twoEdges` test the time and query counts.
-/

namespace IsolationMonitoring.Examples

open Cslib.Algorithms.Lean

/-- The verdicts of the search checker for the six levels, from RC to SER. -/
def verdicts (H : History ℕ ℕ) : List Bool := Level.all.map fun I => Reference.search I H

/-- The verdicts of the saturation checker for RC, RA, and CC. -/
def weakVerdicts (H : History ℕ ℕ) : List Bool :=
  [Level.rc, Level.ra, Level.cc].map fun I => Reference.saturation I H

/-! ### The classification of the anomaly histories -/

#guard verdicts nonMonotonicRead = [false, false, false, false, false, false]
#guard verdicts fracturedRead = [true, false, false, false, false, false]
#guard verdicts causalityViolation = [true, true, false, false, false, false]
#guard verdicts longFork = [true, true, true, false, false, false]
#guard verdicts lostUpdate = [true, true, true, true, false, false]
#guard verdicts writeSkew = [true, true, true, true, true, false]
#guard verdicts serialHistory = [true, true, true, true, true, true]

/-! ### The saturation checker agrees with the search checker -/

#guard [nonMonotonicRead, fracturedRead, causalityViolation, longFork, lostUpdate, writeSkew,
  serialHistory].all fun H => weakVerdicts H = (verdicts H).take 3

/-! ### Finite relations -/

#guard FinRel.reachable [(1, 2), (2, 3), (4, 5)] 1 3
#guard !FinRel.reachable [(1, 2), (2, 3), (4, 5)] 3 1
#guard !FinRel.reachable [(1, 2), (2, 3), (4, 5)] 1 5
#guard FinRel.acyclicB [(1, 2), (2, 3), (4, 5)]
#guard !FinRel.acyclicB [(1, 2), (2, 3), (3, 1)]

/-! ### Histories and arrivals -/

#guard History.ofTrace writeSkew.arrivals = writeSkew
#guard writeSkew.numSessions = 3 ∧ writeSkew.numTxns = 3 ∧ writeSkew.numOps = 8
#guard writeSkew.numKeys = 2
#guard (Params.ofTrace serialHistory.arrivals).txns = 4

/-! ### Conversions between checkers -/

#guard (Reference.search .si).rerun.verdictAfter writeSkew.arrivals
#guard !(Reference.search .ser).rerun.verdictAfter writeSkew.arrivals
#guard (Reference.search .ser).rerun.toOffline serialHistory

/-! ### Costs -/

/-- An offline algorithm that uses one time unit for each input element. -/
def linearAlg : OfflineAlg (List ℕ) ℕ := fun l => TimeM.tick l.length >>= fun _ => pure l.sum

#guard linearAlg.rerun.output [1, 2, 3, 4] = 10
#guard linearAlg.rerun.totalTime [1, 2, 3, 4] = 1 + 2 + 3 + 4

/-- A query program: add two edges, then ask if `1` reaches `3`. -/
def twoEdges : ReachProg ℕ Bool :=
  ReachProg.addEdge 1 2 >>= fun _ => ReachProg.addEdge 2 3 >>= fun _ => ReachProg.reachable 1 3

#guard ((ReachImpl.naive ℕ).run twoEdges []).ret.1
#guard (ReachImpl.naive ℕ).numQueries twoEdges [] = 3

end IsolationMonitoring.Examples
