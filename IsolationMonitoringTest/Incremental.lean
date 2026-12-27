module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Executable checks of the incremental checkers

The checks compare the verdicts of the two incremental checkers with the verdict of the reference
checker `Reference.saturation`. They do this on each prefix of each input, for RC, RA, and CC. The
implementation of the queries is `ReachImpl.naive`. Other checks compare the number of queries
with the expected number.

## Helper definitions

* `weakLevels`: the levels RC, RA, and CC.
* `naive`: the implementation of the queries.
* `agrees l`: on each prefix of `l`, the two incremental checkers and the reference checker give
  the same verdict.
* `verdicts l`: the verdicts of the incremental checker after the input `l`.
* `writerFirstInputs`: the inputs that satisfy `Admissible.writerFirst`.
* `selfReadInputs`: the inputs that satisfy only `Admissible.prefixResolved`.
* `satisfied`, `violatesRC`, `violatesRA`, `violatesCC`, `oppositeOrders`, `internalOps`: one
  complete input each.
* `threeWriters`, `lateReader`: four arrivals with writes only, and one arrival that reads.
-/

namespace IsolationMonitoring.Incremental.Tests

/-- The three weak levels. -/
def weakLevels : List Level := [.rc, .ra, .cc]

/-- The naive implementation of the queries. -/
abbrev naive : ReachImpl TxnId := ReachImpl.naive TxnId

/-- On each prefix of `l`, the two incremental checkers agree with the reference checker. -/
def agrees (l : List (Arrival ℕ ℕ)) : Bool :=
  weakLevels.all fun I => l.inits.all fun p =>
    (checker I naive).verdictAfter p = Reference.saturation I (History.ofTrace p) &&
      (lastWriterChecker I naive).verdictAfter p = Reference.saturation I (History.ofTrace p)

/-- The verdicts of the incremental checker after the full input, for RC, RA, and CC. -/
def verdicts (l : List (Arrival ℕ ℕ)) : List Bool :=
  weakLevels.map fun I => (checker I naive).verdictAfter l

/-! ### The inputs. Key `x` is `0`, and key `y` is `1`. -/

/-- Each reader reads the latest values. -/
def satisfied : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1, .write 1 1]⟩⟩, ⟨1, ⟨[.read 0 1, .write 0 2]⟩⟩,
    ⟨2, ⟨[.read 0 2, .read 1 1]⟩⟩, ⟨0, ⟨[.read 0 2, .write 1 2]⟩⟩, ⟨2, ⟨[.read 1 2]⟩⟩]

/-- The reader reads the new `x`, and then it reads the old `y`. This violates RC. -/
def violatesRC : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1, .write 1 1]⟩⟩, ⟨0, ⟨[.write 0 2, .write 1 2]⟩⟩,
    ⟨1, ⟨[.read 0 2, .read 1 1]⟩⟩, ⟨2, ⟨[.read 0 2]⟩⟩]

/-- The reader reads the old `y`, and then it reads the new `x`. This violates RA, but not RC. -/
def violatesRA : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1, .write 1 1]⟩⟩, ⟨0, ⟨[.write 0 2, .write 1 2]⟩⟩,
    ⟨1, ⟨[.read 1 1, .read 0 2]⟩⟩]

/-- The reader sees an effect, but not the cause. This violates CC, but not RA. -/
def violatesCC : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1]⟩⟩, ⟨0, ⟨[.write 0 2]⟩⟩, ⟨1, ⟨[.read 0 2, .write 1 1]⟩⟩,
    ⟨2, ⟨[.read 1 1, .read 0 1]⟩⟩]

/-- Two sessions see two independent writes in opposite orders. This violates CC, but not RA. The
two inferred edges make the cycle. The last arrival comes after the violation. -/
def oppositeOrders : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1]⟩⟩, ⟨1, ⟨[.write 0 2]⟩⟩, ⟨2, ⟨[.read 0 1]⟩⟩, ⟨3, ⟨[.read 0 2]⟩⟩,
    ⟨2, ⟨[.read 0 2]⟩⟩, ⟨3, ⟨[.read 0 1]⟩⟩, ⟨2, ⟨[.read 0 1]⟩⟩]

/-- Transactions with an internal read and with two writes of one key. -/
def internalOps : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1, .read 0 1, .write 0 2]⟩⟩, ⟨1, ⟨[.read 0 2, .write 0 3, .read 0 3]⟩⟩,
    ⟨0, ⟨[.read 0 3]⟩⟩, ⟨1, ⟨[.read 0 2]⟩⟩]

/-- One writer of `x` in session 1, and then three writers of `x` in session 0. The last writer
also writes `y`. No arrival reads. -/
def threeWriters : List (Arrival ℕ ℕ) :=
  [⟨1, ⟨[.write 0 9]⟩⟩, ⟨0, ⟨[.write 0 1]⟩⟩, ⟨0, ⟨[.write 0 2]⟩⟩,
    ⟨0, ⟨[.write 0 3, .write 1 3]⟩⟩]

/-- A reader that can arrive after `threeWriters`. It reads `y` from session 0 and `x` from
session 1. All writers of session 0 are its predecessors. -/
def lateReader : Arrival ℕ ℕ := ⟨2, ⟨[.read 1 3, .read 0 9]⟩⟩

/-- The writer-first inputs of the checks. -/
def writerFirstInputs : List (List (Arrival ℕ ℕ)) :=
  [satisfied, violatesRC, violatesRA, violatesCC, oppositeOrders, internalOps,
    threeWriters ++ [lateReader], crossedReadsInput]

/-- The inputs in which a transaction reads its own later write. -/
def selfReadInputs : List (List (Arrival ℕ ℕ)) := [selfReaderInput, selfReaderOutInput]

/-! ### The conditions on the inputs -/

#guard writerFirstInputs.all fun l => decide (Admissible.writerFirst l)
#guard selfReadInputs.all fun l =>
  decide (Admissible.prefixResolved l) && !decide (Admissible.writerFirst l)

/-! ### The verdicts -/

#guard writerFirstInputs.all agrees
#guard selfReadInputs.all agrees

#guard verdicts satisfied = [true, true, true]
#guard verdicts violatesRC = [false, false, false]
#guard verdicts violatesRA = [true, false, false]
#guard verdicts violatesCC = [true, true, false]
#guard verdicts (oppositeOrders.take 5) = [true, true, true]
#guard verdicts oppositeOrders = [true, true, false]
#guard verdicts internalOps = [true, false, false]
#guard verdicts crossedReadsInput = [true, false, false]
#guard verdicts selfReaderInput = [false, false, false]

/-! ### The number of queries -/

-- One session edge, two write-read edges, and one new inferred edge (for `y`). The inferred edge
-- for `x` is an old edge, so the step does not add it again.
#guard stepQueries (fullRule .cc) naive (satisfied.take 4) ⟨2, ⟨[.read 1 2, .read 0 2]⟩⟩ =
  1 + 2 + 2 * 1

-- No session edge, two write-read edges, and one inferred edge from each writer of session 0.
#guard stepQueries (fullRule .cc) naive threeWriters lateReader = 0 + 2 + 2 * 3

-- The checker with the last eligible writers adds one inferred edge in place of three.
#guard stepQueries (lastWriterRule .cc) naive threeWriters lateReader = 0 + 2 + 2 * 1

end IsolationMonitoring.Incremental.Tests
