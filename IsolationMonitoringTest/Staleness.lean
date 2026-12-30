module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Executable checks of the checker for inputs with a staleness bound

The checks compare `Staleness.staleChecker` with the reference saturation checker. They use small
inputs that a person wrote, and pseudo-random inputs. They also examine the size of the state. The
modules in `StalenessLong/` use the helpers of this file for longer inputs. Each level has one
module.

## Main definitions

* `isStale d l`: a Boolean test for `Admissible.stale d l`. It does not use the checker.
* `decisionsAgree d l`: compare the decisions for `Fresh` and `Admissible.stale` with the
  Boolean tests `isFresh` and `isStale`.
* `agreeAt I d l`: the checker and the reference checker give the same verdicts for the level `I`.
  The comparison examines each prefix of the input `l`.
* `agree d l`: the same comparison for RC, RA, and CC.
* `stateAfter I d l`: the state of the checker after an input. The size tests use it.
* `randomInput K k d m n s`: a pseudo-random input with `n` transactions and arrival staleness `d`.
* `randomInputs n seeds`, `longInputs n m seeds`: pseudo-random inputs for some values of the
  parameters.
-/

namespace IsolationMonitoring.Staleness

open Incremental (arrivalIds)

-- Test definitions are private by default. The definitions `agreeAt`, `isStale` and `longInputs`
-- are public because other test modules use them. The modules in `StalenessLong/` use all three.
-- The module `StalenessLowerBound` uses `isStale`.

/-- The weak levels. -/
def weakLevels : List Level := [.rc, .ra, .cc]

/-- The state of the checker after an input. -/
def stateAfter (I : Level) (d : ℕ) (l : List (Arrival ℕ ℕ)) : State ℕ ℕ := (staleChecker I d).run l

/-- The verdicts of the checker for RC, RA, and CC. -/
def staleVerdicts (d : ℕ) (l : List (Arrival ℕ ℕ)) : List Bool :=
  weakLevels.map fun I => (staleChecker I d).verdictAfter l

/-- The verdicts of the reference checker for RC, RA, and CC. -/
def referenceVerdicts (l : List (Arrival ℕ ℕ)) : List Bool :=
  weakLevels.map fun I => Reference.saturation I (History.ofTrace l)

/-- The checker and the reference checker agree after each arrival, for the level `I`. -/
public def agreeAt (I : Level) (d : ℕ) (l : List (Arrival ℕ ℕ)) : Bool :=
  (List.range (l.length + 1)).all fun n =>
    (staleChecker I d).verdictAfter (l.take n) = Reference.saturation I (History.ofTrace (l.take n))

/-- The checker and the reference checker agree after each arrival, for RC, RA, and CC. -/
def agree (d : ℕ) (l : List (Arrival ℕ ℕ)) : Bool := weakLevels.all fun I => agreeAt I d l

/-- Each external read returns one of the last `d` versions of its key that arrived before the
reader. The function calculates the versions from the input. It does not use the checker. -/
def isFresh (d : ℕ) (l : List (Arrival ℕ ℕ)) : Bool :=
  l.zipIdx.all fun (a, i) =>
    a.txn.extReads.all fun kv => decide (kv.2 ∈ (versions (l.take i) kv.1).take d)

/-- The input satisfies the conditions of `Admissible.stale d`. -/
public def isStale (d : ℕ) (l : List (Arrival ℕ ℕ)) : Bool :=
  decide (History.ofTrace l).Differentiated && decide (History.ofTrace l).IntConsistent &&
    isFresh d l

/-- Both decisions agree with the tests that use the index of each arrival. -/
def decisionsAgree (d : ℕ) (l : List (Arrival ℕ ℕ)) : Bool :=
  (decide (Fresh d l) == isFresh d l) && (decide (Admissible.stale d l) == isStale d l)

/-! ### Inputs that a person wrote. The keys are `0` and `1`. -/

/-- The reader sees the write of key 1, and it reads an old version of key 0. -/
def causal : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1]⟩⟩, ⟨0, ⟨[.write 0 2]⟩⟩, ⟨1, ⟨[.read 0 2, .write 1 1]⟩⟩,
    ⟨2, ⟨[.read 1 1, .read 0 1]⟩⟩]

/-- The reader reads the two keys from different transactions of one session. -/
def fractured : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1, .write 1 1]⟩⟩, ⟨0, ⟨[.write 0 2, .write 1 2]⟩⟩,
    ⟨1, ⟨[.read 0 1, .read 1 2]⟩⟩]

/-- The reader reads the new version of key 0 first, and then the old version of key 1. -/
def nonMonotonic : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1, .write 1 1]⟩⟩, ⟨0, ⟨[.write 0 2, .write 1 2]⟩⟩,
    ⟨1, ⟨[.read 0 2, .read 1 1]⟩⟩]

/-- Internal reads and two writes of one key in one transaction. -/
def internal : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1, .read 0 1, .write 0 2, .read 0 2]⟩⟩, ⟨1, ⟨[.read 0 2, .write 0 3, .read 0 3]⟩⟩,
    ⟨0, ⟨[.read 0 3]⟩⟩]

/-- A read of a value that is not the last write of its writer. -/
def intermediate : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1, .write 0 2]⟩⟩, ⟨1, ⟨[.read 0 1]⟩⟩]

/-- A transaction that reads a value and then writes the same value. -/
def selfRead : List (Arrival ℕ ℕ) := [⟨0, ⟨[.read 0 1, .write 0 1]⟩⟩]

/-- A transaction whose internal read does not return its last write. -/
def inconsistent : List (Arrival ℕ ℕ) := [⟨0, ⟨[.write 0 1, .read 0 2]⟩⟩]

/-- Two transactions write the same value to the same key. -/
def duplicate : List (Arrival ℕ ℕ) := [⟨0, ⟨[.write 0 1]⟩⟩, ⟨1, ⟨[.write 0 1]⟩⟩]

#guard staleVerdicts 2 causal = [true, true, false]
#guard staleVerdicts 2 fractured = [true, false, false]
#guard staleVerdicts 2 nonMonotonic = [false, false, false]
#guard staleVerdicts 1 internal = [true, true, true]
#guard [causal, fractured, nonMonotonic, internal].all (agree 2)

example : (staleChecker .cc 2).verdictAfter causal = false := by decide +kernel

/-! ### Decisions for the two staleness conditions -/

example : Fresh 2 fractured ∧ ¬ Fresh 1 fractured := by decide
example : Fresh 2 fractured ∧ ¬ Fresh 1 fractured := by decide +kernel
example : Admissible.stale 2 fractured ∧ ¬ Admissible.stale 1 fractured := by decide
example : Admissible.stale 2 fractured ∧ ¬ Admissible.stale 1 fractured := by decide +kernel
example : Fresh 1 inconsistent ∧ ¬ Admissible.stale 1 inconsistent := by decide +kernel
example : Fresh 1 duplicate ∧ ¬ Admissible.stale 1 duplicate := by decide +kernel

#guard [0, 1, 2, 5].all fun d =>
  [[], causal, fractured, nonMonotonic, internal, intermediate, selfRead, inconsistent, duplicate,
    nonMonotonic ++ [⟨2, ⟨[.read 0 7]⟩⟩]].all (decisionsAgree d)

/-! ### Reads outside the staleness bound -/

#guard !(stateAfter .cc 2 causal).broken
#guard (stateAfter .cc 1 causal).broken
#guard (stateAfter .cc 1 internal).broken = false
#guard (stateAfter .cc 5 intermediate).broken
-- the checker does not report a violation for a read outside the staleness bound
#guard staleVerdicts 1 causal = [true, true, true]
-- a reported violation stays after a read outside the staleness bound
#guard staleVerdicts 2 (nonMonotonic ++ [⟨2, ⟨[.read 0 7]⟩⟩]) = [false, false, false]
-- an external read returns the last write of its reader: only `prefixResolved` permits this input
#guard Admissible.prefixResolved selfRead ∧ ¬ Admissible.writerFirst selfRead
#guard (stateAfter .cc 5 selfRead).broken

/-! ### The arrival order with staleness 1 -/

-- for `inconsistent`, the arrival order is a commit order, but it is not a serial schedule
#guard isFresh 1 inconsistent
#guard decide (History.ofTrace inconsistent).Differentiated
example : SatWith .ser (History.ofTrace inconsistent).toAbs (ltOf (arrivalIds inconsistent)) :=
  satWith_ser_arrivalIds (by decide) (by decide)
example : ¬ (History.ofTrace inconsistent).SerialOrder (arrivalIds inconsistent) :=
  fun h => absurd h.2.2 (by decide)

/-! ### Pseudo-random inputs -/

/-- The next pseudo-random number. -/
def rnd (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A number from the pseudo-random number `s`. If `0 < n`, the result is less than `n`. If `n = 0`,
the result is 0. -/
def pick (s n : ℕ) : ℕ := (s / 2 ^ 33) % max n 1

#guard pick (rnd 7) 0 = 0
#guard (List.range 100).all fun s => pick (rnd s) 3 < 3

/-- One pseudo-random operation of a transaction with the earlier operations `ops`. The list `vs`
contains the versions of the earlier transactions with their keys, the newest version first. The
number `v` is a new value. The key is less than `K`, or it is 0 if `K = 0`. -/
def randomOp (K d s v : ℕ) (vs : List (ℕ × ℕ)) (ops : List (Op ℕ ℕ)) : Op ℕ ℕ :=
  let k := pick (rnd s) K
  let versions := ((vs.filter fun p => p.1 = k).map Prod.snd).take d
  if pick (rnd (rnd s)) 5 < 3 then
    match (Txn.mk ops).lastWrite k with
    | some x => .read k x
    | none => match versions[pick (rnd (rnd (rnd s))) versions.length]? with
      | some x => .read k x
      | none => .write k v
  else .write k v

/-- The last `n` transactions of a pseudo-random input, with `m` operations in each transaction. The
list `vs` must contain the versions of the earlier transactions with their keys, the newest version
first. -/
def randomSuffix (K k d m : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → List (Arrival ℕ ℕ)
  | 0, _, _ => []
  | n + 1, s, vs =>
    let T : Txn ℕ ℕ := ⟨(List.range m).foldl (fun ops i =>
      ops ++ [randomOp K d (rnd (s + i + 1)) (m * n + i + 1) vs ops]) []⟩
    let new := T.writeKeys.dedup.filterMap fun x => (T.lastWrite x).map fun v => (x, v)
    ⟨pick (rnd s) k, T⟩ :: randomSuffix K k d m n (rnd (rnd s)) (new ++ vs)

/-- A pseudo-random input for the pseudo-random number `s`. It has `n` transactions with `m`
operations, at most `max K 1` keys, and at most `max k 1` sessions. It has arrival staleness `d`.
All parameters are arbitrary. -/
def randomInput (K k d m n s : ℕ) : List (Arrival ℕ ℕ) := randomSuffix K k d m n s []

/-- Pseudo-random inputs with `n` transactions and three operations in each transaction, for some
values of the parameters `K`, `k`, and `d`. -/
def randomInputs (n seeds : ℕ) : List (ℕ × ℕ × ℕ × List (Arrival ℕ ℕ)) :=
  [(1, 2, 1), (1, 2, 2), (1, 3, 2), (2, 2, 2), (2, 3, 2), (2, 2, 3)].flatMap fun (K, k, d) =>
    (List.range seeds).map fun i => (K, k, d, randomInput K k d 3 n (104729 * i + 7))

/-- Longer pseudo-random inputs with `n` transactions, `m` operations in each transaction, and
arrival staleness 2. -/
public def longInputs (n m seeds : ℕ) : List (List (Arrival ℕ ℕ)) :=
  [(1, 2), (2, 3)].flatMap fun (K, k) =>
    (List.range seeds).map fun i => randomInput K k 2 m n (104729 * i + 7)

-- the inputs have arrival staleness `d`, and the flag `broken` agrees with this
#guard (randomInputs 8 4).all fun (_, _, d, l) => isStale d l && !(stateAfter .cc d l).broken
#guard (randomInputs 8 4 ++ randomInputs 60 1).all fun (_, _, d, l) => decisionsAgree d l
-- the generator also accepts the value 0 for each parameter
#guard [randomInput 0 0 0 0 4 7, randomInput 0 2 1 3 4 7, randomInput 2 0 0 3 4 7].all
  fun l => isStale 1 l && decisionsAgree 1 l

-- the inputs contain violations and satisfied histories
#guard (randomInputs 8 4).any fun (_, _, _, l) => referenceVerdicts l = [true, true, true]
#guard (randomInputs 8 4).any fun (_, _, _, l) => referenceVerdicts l = [true, false, false]
#guard (randomInputs 8 4).any fun (_, _, _, l) => referenceVerdicts l = [false, false, false]

-- the two checkers agree after each arrival
#guard (randomInputs 8 4).all fun (_, _, d, l) => agree d l

-- after 60 arrivals, the state contains at most the number of transactions of the bound
#guard (randomInputs 60 1).all fun (K, k, d, l) =>
  !(stateAfter .cc d l).broken && (stateAfter .cc d l).kept.length ≤ keptBound d K k

#guard keptBound 1 1 2 = 9
#guard keptBound 2 2 2 = 30

end IsolationMonitoring.Staleness
