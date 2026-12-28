module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Executable checks of the incremental checkers

The checks compare the verdicts of the two incremental checkers with the verdict of the reference
checker `Reference.saturation`. They do this on each prefix of each input, for RC, RA, and CC. The
implementation of the queries is `ReachImpl.naive`. Other checks compare the number of queries
of one step and of a full run with the expected number. The last checks compare the reverse edges
of a read with its age.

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
* `sessionCount l`, `wrCount l`, `inferredCount I l`: the numbers `s`, `W`, and `D` of the closed
  form of the total.
* `closedForm l`: the closed form of the total is true for `l`, for RC, RA, and CC.
* `boundsHold l`: the general upper bounds are true for `l`, for RC, RA, and CC.
* `baseRule`: an edge rule that also selects the base edges.
* `reverseCount I l t r`: the number of reverse edges that the read `r` of `t` gives.
* `reverseLeAge l`: each read of `l` gives at most as many reverse edges as its age.
* `allAgeZero l`: each read of `l` has the age 0.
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

/-- The inputs in which a transaction reads the value of its own last write. -/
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

-- One session edge, two write-read edges, and one new inferred edge (for `y`). The rule selected
-- the inferred edge for `x` for an earlier arrival, so the step does not add it again.
#guard stepQueries (fullRule .cc) naive (satisfied.take 4) ⟨2, ⟨[.read 1 2, .read 0 2]⟩⟩ =
  1 + 2 + 2 * 1

-- No session edge, two write-read edges, and one inferred edge from each writer of session 0.
#guard stepQueries (fullRule .cc) naive threeWriters lateReader = 0 + 2 + 2 * 3

-- The checker with the last eligible writers adds one inferred edge in place of three.
#guard stepQueries (lastWriterRule .cc) naive threeWriters lateReader = 0 + 2 + 2 * 1

/-! ### The total number of queries -/

/-- The number of nonempty sessions. -/
def sessionCount (l : List (Arrival ℕ ℕ)) : ℕ := (l.map Arrival.sid).dedup.length

/-- The number of write-read pairs. -/
def wrCount (l : List (Arrival ℕ ℕ)) : ℕ :=
  ((arrivalIds l).flatMap fun t =>
    ((History.ofTrace l).toAbs.reads t).map fun x => (x.2, t)).dedup.length

/-- The number of inferred pairs. -/
def inferredCount (I : Level) (l : List (Arrival ℕ ℕ)) : ℕ :=
  ((History.ofTrace l).toAbs.inferredEdges (History.ofTrace l).ids I).dedup.length

/-- The closed form `total + s = N + W + 2 * D` is true for `l`. -/
def closedForm (l : List (Arrival ℕ ℕ)) : Bool :=
  weakLevels.all fun I => totalQueries (fullRule I) naive l + sessionCount l =
    l.length + wrCount l + 2 * inferredCount I l

/-- The upper bounds on `W`, on `D` for a satisfied input, and on `D` for RC. -/
def boundsHold (l : List (Arrival ℕ ℕ)) : Bool :=
  let r := (l.map fun a => a.txn.extReads.length).foldl max 0
  wrCount l ≤ numExtReads l && inferredCount .rc l ≤ l.length * (r * (r - 1) / 2) &&
    weakLevels.all fun I => !Reference.saturation I (History.ofTrace l) ||
      decide (2 * inferredCount I l ≤ l.length * (l.length - 1))

/-- A rule for CC that also selects the base edges. -/
def baseRule : EdgeRule ℕ ℕ where
  edges H a := (fullRule .cc).edges H a ++ baseEdges H a
  bad _ _ := false

#guard (writerFirstInputs ++ selfReadInputs).all closedForm
#guard (writerFirstInputs ++ selfReadInputs).all boundsHold

-- The closed form is only for `fullRule`. The rule `baseRule` adds the write-read edge two times.
#guard totalQueries (fullRule .cc) naive [writeArrival 0 1, readArrival 1 1] = 1
#guard totalQueries baseRule naive [writeArrival 0 1, readArrival 1 1] = 1 + 2 * 1

/-! ### The families -/

#guard (List.range 5).all fun m => decide (Admissible.writerFirst (rectangle m))
#guard (List.range 5).all fun m => decide (Admissible.writerFirst (denseRC m))
#guard (List.range 4).all fun m =>
  totalQueries (fullRule .ra) naive (rectangle m) = 2 * m ^ 2 + 4 * m - 2
#guard (List.range 4).all fun m =>
  totalQueries (fullRule .cc) naive (rectangle m) = 3 * m ^ 2 + 3 * m - 2
#guard [2, 3, 4, 5].all fun m => totalQueries (fullRule .rc) naive (denseRC m) = m ^ 2 + m - 1
#guard (List.range 3).all fun m =>
  Level.all.all fun I => Reference.search I (History.ofTrace (rectangle m))
#guard (List.range 4).all fun m => Level.all.all fun I =>
  Reference.search I (History.ofTrace (denseRC m)) = decide (I = .rc ∨ m ≤ 1)
#guard verdicts (rectangle 3) = [true, true, true]
#guard verdicts (denseRC 4) = [true, false, false]

/-! ### The reverse edges and the age of a read -/

/-- The number of reverse edges that the read `r = ((k, w), j)` of `t` gives. -/
def reverseCount (I : Level) (l : List (Arrival ℕ ℕ)) (t : TxnId) (r : (ℕ × TxnId) × ℕ) : ℕ :=
  ((arrivalIds l).filter fun u => u ≠ r.1.2 ∧ r.1.1 ∈ (History.ofTrace l).toAbs.writeKeys u ∧
    I.premiseFin (History.ofTrace l).toAbs (arrivalIds l) (fun _ _ => False) u t r.2 ∧
    arrivalPos l r.1.2 < arrivalPos l u).length

/-- Each read gives at most as many reverse edges as its age. -/
def reverseLeAge (l : List (Arrival ℕ ℕ)) : Bool :=
  weakLevels.all fun I => (arrivalIds l).all fun t =>
    ((History.ofTrace l).toAbs.reads t).zipIdx.all fun r =>
      reverseCount I l t r ≤ readAge l t r.1.1 r.1.2

/-- Each read has the age 0. -/
def allAgeZero (l : List (Arrival ℕ ℕ)) : Bool :=
  (arrivalIds l).all fun t => ((History.ofTrace l).toAbs.reads t).all fun x =>
    readAge l t x.1 x.2 = 0

#guard (reverseCycleInput :: writerFirstInputs).all reverseLeAge

-- The age 0 is possible for an input with external reads, and then each level holds.
#guard allAgeZero satisfied && decide (numExtReads satisfied = 5)
#guard Level.all.all fun I => Reference.search I (History.ofTrace satisfied)
#guard !allAgeZero reverseCycleInput

-- For `1 ≤ m`, the first read of `rectangle m` and of `denseRC m` has the age `m - 1`.
#guard readAge (rectangle 3) ⟨0, 3⟩ 0 ⟨1, 0⟩ = 2
#guard readAge (denseRC 4) ⟨0, 2⟩ 0 ⟨0, 0⟩ = 3
#guard verdicts (reverseCycleInput.take 3) = [true, true, true]
#guard verdicts reverseCycleInput = [false, false, false]

end IsolationMonitoring.Incremental.Tests
