module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Executable checks of the checker for CC with one key

The checker `Optimal.CC.OneKey.checker` and the reference checker for CC run on inputs without a
late writer. The checks also use two inputs on which CC and an adjacent level give different
verdicts. A wrong result makes `lake test` fail.

## Main definitions

* `Optimal.CC.OneKey.agrees l`: after the input `l`, the verdict of the checker is the verdict of
  the reference checker for CC.
* `Optimal.CC.OneKey.arrivals S V`: the arrivals with one read, one write, a read and a write, or
  two reads, for `S` sessions and `V` values.
* `Optimal.CC.OneKey.inputs al n`: the inputs of length `n` or less with arrivals from `al`.
* `Optimal.CC.OneKey.allAgree ls`: `agrees` holds for each input of `ls` without a late writer.
* `Optimal.CC.OneKey.below l x y`: the order of the state after `l` relates `x` and `y`.
* `Optimal.CC.OneKey.readPairs k`: after two writes, each of `k` new sessions reads 0 and
  then 1. The tests check the verdict, the order and state equality after repeated reads.
-/

namespace IsolationMonitoring.Optimal.CC.OneKey

open History

/-- After the input `l`, the verdict of the checker is the verdict of the reference checker for
CC. -/
def agrees (l : List (Arrival Unit ℕ)) : Bool :=
  (checker ℕ).verdictAfter l == Reference.saturation .cc (ofTrace l)

/-- The arrivals with one read, one write, a read and a write, or two reads, for `S` sessions and
`V` values. -/
def arrivals (S V : ℕ) : List (Arrival Unit ℕ) :=
  (List.range S).flatMap fun s =>
    (List.range V).flatMap fun u =>
      [⟨s, ⟨[.read () u]⟩⟩, ⟨s, ⟨[.write () u]⟩⟩] ++
        (List.range V).flatMap fun v =>
          [⟨s, ⟨[.read () u, .write () v]⟩⟩, ⟨s, ⟨[.read () u, .read () v]⟩⟩]

/-- The inputs of length `n` or less with arrivals from `al`. -/
def inputs (al : List (Arrival Unit ℕ)) : ℕ → List (List (Arrival Unit ℕ))
  | 0 => [[]]
  | n + 1 => [] :: (inputs al n).flatMap fun l => al.map fun a => a :: l

/-- The inputs of `ls` without a late writer. -/
def admissible (ls : List (List (Arrival Unit ℕ))) : List (List (Arrival Unit ℕ)) :=
  ls.filter fun l => decide (Admissible.noLateWriter l)

/-- `agrees` holds for each input of `ls` without a late writer. -/
def allAgree (ls : List (List (Arrival Unit ℕ))) : Bool := (admissible ls).all agrees

/-- The order of the state after `l` relates `x` and `y`. The result is `false` after a
violation. -/
def below (l : List (Arrival Unit ℕ)) (x y : ℕ) : Bool :=
  match (checker ℕ).run l with
  | some σ => σ.below x y
  | none => false

/-! ### The checker and the reference checker -/

#guard (arrivals 2 2).length = 24
#guard (inputs (arrivals 2 2) 3).length = 14425

-- Some of the inputs are admissible, and some of the admissible inputs violate CC.
#guard (admissible (inputs (arrivals 2 2) 2)).length = 309
#guard (admissible (inputs (arrivals 2 2) 3)).length = 3957
#guard ((admissible (inputs (arrivals 2 2) 3)).filter fun l =>
  !Reference.saturation .cc (ofTrace l)).length = 88

-- Two sessions and two values, three arrivals.
#guard allAgree (inputs (arrivals 2 2) 3)

-- Three sessions and three values, two arrivals.
#guard allAgree (inputs (arrivals 3 3) 2)

-- An external read without a writer has no effect.
#guard decide (Admissible.noLateWriter [⟨0, readTxn 7⟩, ⟨0, writeTxn 1⟩, ⟨1, readTxn 1⟩])
#guard agrees [⟨0, readTxn 7⟩, ⟨0, writeTxn 1⟩, ⟨1, readTxn 1⟩]
#guard (checker ℕ).verdictAfter [⟨0, readTxn 7⟩, ⟨0, writeTxn 1⟩, ⟨1, readTxn 1⟩]

-- A late writer is not admissible.
#guard !decide (Admissible.noLateWriter [⟨0, readTxn 1⟩, ⟨0, writeTxn 1⟩])

/-! ### CC and the adjacent levels -/

-- The input `causal` satisfies RA and does not satisfy CC. The checker rejects it.
#guard decide (Admissible.writerFirst causal)
#guard Reference.saturation .ra (ofTrace causal)
#guard !Reference.saturation .cc (ofTrace causal)
#guard !(checker ℕ).verdictAfter causal
#guard agrees causal

-- The input `lostUpdate` satisfies CC and does not satisfy SI. The checker accepts it.
#guard decide (Admissible.writerFirst lostUpdate)
#guard Reference.saturation .cc (ofTrace lostUpdate)
#guard !Reference.search .si (ofTrace lostUpdate)
#guard (checker ℕ).verdictAfter lostUpdate
#guard agrees lostUpdate

/-! ### The states -/

-- The order of the state is the order of the writes of one session.
#guard below (writes [2, 0, 1]) 2 0 && below (writes [2, 0, 1]) 0 1 && below (writes [2, 0, 1]) 2 1
#guard !below (writes [2, 0, 1]) 0 2 && !below (writes [2, 0, 1]) 1 0
#guard below (writes [2, 0, 1]) 2 0 != below (writes [0, 2, 1]) 2 0

-- Writes of two sessions are not ordered. A read of the two versions by one session orders them.
#guard !below [⟨0, writeTxn 1⟩, ⟨1, writeTxn 2⟩] 1 2
#guard !below [⟨0, writeTxn 1⟩, ⟨1, writeTxn 2⟩] 2 1
#guard below [⟨0, writeTxn 1⟩, ⟨1, writeTxn 2⟩, ⟨2, readTxn 1⟩, ⟨2, readTxn 2⟩] 1 2
#guard !below [⟨0, writeTxn 1⟩, ⟨1, writeTxn 2⟩, ⟨2, readTxn 1⟩, ⟨2, readTxn 2⟩] 2 1

-- The continuation with two reads by a new session gives different verdicts after two inputs
-- with different orders.
#guard (checker ℕ).verdictAfter (writes [1, 2] ++ [⟨5, readTxn 1⟩, ⟨5, readTxn 2⟩])
#guard !(checker ℕ).verdictAfter (writes [2, 1] ++ [⟨5, readTxn 1⟩, ⟨5, readTxn 2⟩])
#guard agrees (writes [1, 2] ++ [⟨5, readTxn 1⟩, ⟨5, readTxn 2⟩])
#guard agrees (writes [2, 1] ++ [⟨5, readTxn 1⟩, ⟨5, readTxn 2⟩])

/-- Sessions 0 and 1 write 0 and 1. Each new session reads both values in separate arrivals. -/
def readPairs (k : ℕ) : List (Arrival Unit ℕ) :=
  [⟨0, writeTxn 0⟩, ⟨1, writeTxn 1⟩] ++
    (List.range k).flatMap fun i => [⟨i + 2, readTxn 0⟩, ⟨i + 2, readTxn 1⟩]

#guard (checker ℕ).verdictAfter (readPairs 100)
#guard below (readPairs 100) 0 1 && !below (readPairs 100) 1 0
#guard !(checker ℕ).verdictAfter (readPairs 100 ++ [⟨2, readTxn 0⟩])

-- Repeated reads of the current version leave all three tables unchanged.
#guard decide ((checker ℕ).run (readPairs 100) =
  (checker ℕ).run (readPairs 100 ++ List.replicate 200 ⟨2, readTxn 1⟩))

-- The order of independent writes does not affect equality of the finite data.
#guard decide ((checker ℕ).run [⟨0, writeTxn 0⟩, ⟨1, writeTxn 1⟩] =
  (checker ℕ).run [⟨1, writeTxn 1⟩, ⟨0, writeTxn 0⟩])

example : (checker ℕ).run [⟨0, writeTxn 0⟩, ⟨1, writeTxn 1⟩] =
    (checker ℕ).run [⟨1, writeTxn 1⟩, ⟨0, writeTxn 0⟩] := by decide +kernel

end IsolationMonitoring.Optimal.CC.OneKey
