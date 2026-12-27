module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Executable checks of the checker for inputs with a staleness bound

The checks compare `Staleness.staleChecker` with the reference saturation checker. They use small
inputs that a person wrote, and pseudo-random inputs. They also examine the size of the state.
-/

namespace IsolationMonitoring.Staleness

/-- The weak levels. -/
def weakLevels : List Level := [.rc, .ra, .cc]

/-- The state of the checker after an input. -/
def stateAfter (I : Level) (d : ℕ) (l : List (Arrival ℕ ℕ)) : State ℕ ℕ :=
  l.foldl (step I d) State.init

/-- The verdicts of the checker for RC, RA, and CC. -/
def staleVerdicts (d : ℕ) (l : List (Arrival ℕ ℕ)) : List Bool :=
  weakLevels.map fun I => (staleChecker I d).verdictAfter l

/-- The verdicts of the reference checker for RC, RA, and CC. -/
def referenceVerdicts (l : List (Arrival ℕ ℕ)) : List Bool :=
  weakLevels.map fun I => Reference.saturation I (History.ofTrace l)

/-- The checker and the reference checker agree after each arrival. -/
def agree (d : ℕ) (l : List (Arrival ℕ ℕ)) : Bool :=
  (List.range (l.length + 1)).all fun n => staleVerdicts d (l.take n) = referenceVerdicts (l.take n)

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

/-- A read of a value that is not the last write of its transaction. -/
def intermediate : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1, .write 0 2]⟩⟩, ⟨1, ⟨[.read 0 1]⟩⟩]

#guard staleVerdicts 2 causal = [true, true, false]
#guard staleVerdicts 2 fractured = [true, false, false]
#guard staleVerdicts 2 nonMonotonic = [false, false, false]
#guard staleVerdicts 1 internal = [true, true, true]
#guard [causal, fractured, nonMonotonic, internal].all (agree 2)

example : (staleChecker .cc 2).verdictAfter causal = false := by decide +kernel

/-! ### Reads that break the assumption -/

#guard !(stateAfter .cc 2 causal).broken
#guard (stateAfter .cc 1 causal).broken
#guard (stateAfter .cc 1 internal).broken = false
#guard (stateAfter .cc 5 intermediate).broken
-- the checker does not report a violation for a read that breaks the assumption
#guard staleVerdicts 1 causal = [true, true, true]
-- a reported violation stays after a read that breaks the assumption
#guard staleVerdicts 2 (nonMonotonic ++ [⟨2, ⟨[.read 0 7]⟩⟩]) = [false, false, false]

/-! ### Pseudo-random inputs -/

/-- The next pseudo-random number. -/
def rnd (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A number less than `n` from a pseudo-random number. -/
def pick (s n : ℕ) : ℕ := (s / 2 ^ 33) % n

/-- One pseudo-random operation of a transaction with the earlier operations `ops`. The list `vs`
contains the versions with their keys, the newest version first. The number `v` is a new value. -/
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

/-- A pseudo-random input with `n` transactions, `K` keys, `k` sessions, three operations in each
transaction, and arrival staleness `d`. -/
def randomInput (K k d : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → List (Arrival ℕ ℕ)
  | 0, _, _ => []
  | n + 1, s, vs =>
    let o₁ := randomOp K d (s + 1) (3 * n + 1) vs []
    let o₂ := randomOp K d (rnd (s + 2)) (3 * n + 2) vs [o₁]
    let o₃ := randomOp K d (rnd (s + 3)) (3 * n + 3) vs [o₁, o₂]
    let T : Txn ℕ ℕ := ⟨[o₁, o₂, o₃]⟩
    let new := T.writeKeys.dedup.filterMap fun x => (T.lastWrite x).map fun v => (x, v)
    ⟨pick (rnd s) k, T⟩ :: randomInput K k d n (rnd (rnd s)) (new ++ vs)

/-- Pseudo-random inputs for some values of the parameters `K`, `k`, and `d`. -/
def randomInputs (n seeds : ℕ) : List (ℕ × ℕ × ℕ × List (Arrival ℕ ℕ)) :=
  [(1, 2, 1), (1, 2, 2), (1, 3, 2), (2, 2, 2), (2, 3, 2), (2, 2, 3)].flatMap fun (K, k, d) =>
    (List.range seeds).map fun i => (K, k, d, randomInput K k d n (104729 * i + 7) [])

-- the inputs are differentiated and well-formed, and the assumption holds
#guard (randomInputs 8 4).all fun (_, _, d, l) =>
  decide (History.ofTrace l).Differentiated && decide (History.ofTrace l).WellFormed &&
    !(stateAfter .cc d l).broken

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
