module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Executable checks for the family with two keys

The `#guard` commands run the reference checkers on the family of
`IsolationMonitoring/Monitoring/TwoKeys/Family.lean` for small sizes. The expected verdict comes
from the bit of the writer that the reader reads. The file also runs the decision procedures for
the assumptions about the arrival order.

## Main definitions

* `TwoKeys.withReader m N p`: the input for the bits of `m`, with one reader.
* `TwoKeys.searchVerdicts l`: the verdicts of the search checker for the six levels.
* `TwoKeys.saturationVerdicts l`: the verdicts of the saturation checker for RC, RA, and CC.
* `TwoKeys.forallInputs N P`: the test `P` succeeds for each number `m < 2 ^ N`.
* `TwoKeys.forallReaders N P`: the test `P` succeeds for each `m < 2 ^ N` and each `p < N`.
* `TwoKeys.selfRead`: an input whose only transaction reads its own later write.
* `TwoKeys.lateWriter`: a clean input whose reader arrives before its writers.
-/

namespace IsolationMonitoring.TwoKeys

/-- The input for the bits of `m`, with the reader for the position `p + 1`. -/
def withReader (m N p : ℕ) : List (Arrival ℕ ℕ) :=
  writers (bits m) N ++ [reader (p + 1) (lastY (bits m) p)]

/-- The verdicts of the search checker for the six levels, from RC to SER. -/
def searchVerdicts (l : List (Arrival ℕ ℕ)) : List Bool :=
  Level.all.map fun I => Reference.search I (History.ofTrace l)

/-- The verdicts of the saturation checker for RC, RA, and CC. -/
def saturationVerdicts (l : List (Arrival ℕ ℕ)) : List Bool :=
  [Level.rc, Level.ra, Level.cc].map fun I => Reference.saturation I (History.ofTrace l)

/-- The test `P` succeeds for each number `m < 2 ^ N`. -/
def forallInputs (N : ℕ) (P : ℕ → Bool) : Bool := (List.range (2 ^ N)).all P

/-- The test `P` succeeds for each number `m < 2 ^ N` and each reader position `p < N`. -/
def forallReaders (N : ℕ) (P : ℕ → ℕ → Bool) : Bool :=
  forallInputs N fun m => (List.range N).all (P m)

/-- One transaction reads the value 7 of key 0 and then writes it. -/
def selfRead : List (Arrival ℕ ℕ) := [⟨0, ⟨[.read 0 7, .write 0 7]⟩⟩]

/-! ### The arrivals of one member of the family -/

#guard writers (bits 2) 2 =
  [⟨0, ⟨[.write 0 0, .write 1 0]⟩⟩, ⟨0, ⟨[.write 0 1]⟩⟩, ⟨0, ⟨[.write 0 2, .write 1 2]⟩⟩]
#guard withReader 2 2 1 = writers (bits 2) 2 ++ [⟨1, ⟨[.read 0 2, .read 1 0]⟩⟩]
#guard (List.range 4).map (lastY (bits 5)) = [0, 1, 1, 3]

/-! ### The verdicts of the reader -/

#guard [1, 2, 3].all fun N => forallReaders N fun m p =>
  searchVerdicts (withReader m N p) = List.replicate 6 (!bits m (p + 1))
#guard [1, 2, 3, 4].all fun N => forallReaders N fun m p =>
  saturationVerdicts (withReader m N p) = List.replicate 3 (!bits m (p + 1))

/-! ### Each input without the reader satisfies each level -/

#guard [0, 1, 2, 3].all fun N => forallInputs N fun m =>
  searchVerdicts (writers (bits m) N) = List.replicate 6 true

/-! ### The inputs satisfy the assumptions, and they have the stated size -/

#guard [1, 2, 3].all fun N => forallReaders N fun m p =>
  let l := withReader m N p
  decide (Admissible.writerFirst l) && decide (Admissible.prefixResolved l) &&
    decide (Targets.Clean l)
#guard [1, 2, 3].all fun N => forallReaders N fun m p =>
  let H := History.ofTrace (withReader m N p)
  H.numKeys = 2 && H.numSessions = 2 && H.numTxns = N + 2
#guard [0, 1, 2, 3].all fun N => forallInputs N fun m =>
  (Params.ofTrace (writers (bits m) N)).ops =
    N + 2 + ((List.range N).filter fun p => bits m (p + 1)).length

/-! ### The two assumptions about the arrival order are different -/

#guard decide (Admissible.prefixResolved selfRead)
#guard !decide (Admissible.writerFirst selfRead)
#guard searchVerdicts selfRead = List.replicate 6 false

/-- The reader arrives before its writers. The input is clean, but its first prefix has reads with
no writer. -/
def lateWriter : List (Arrival ℕ ℕ) := (withReader 0 1 0).reverse

#guard decide (Targets.Clean lateWriter)
#guard !decide (Admissible.prefixResolved lateWriter)
#guard !decide (Admissible.writerFirst lateWriter)

/-! ### The inputs for which a bound of the operations gives no bit bound -/

#guard (Params.ofTrace (twoWriters 4 5)).ops = 2
#guard searchVerdicts (twoWriters 4 5 ++ oldValueReader 5) = List.replicate 6 true
#guard searchVerdicts (twoWriters 5 6 ++ oldValueReader 5) = List.replicate 6 false

end IsolationMonitoring.TwoKeys
