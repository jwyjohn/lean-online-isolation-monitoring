module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Executable checks for inputs with one session

The checks compare `storeVerdict` with `raToSerVerdicts` on inputs with one session.
They use `rcVerdict` to check the order of reads. They also check the inputs of the lower
bounds with the search checker.

The function `session` makes an input from the lists of operations of one session. The lists
`oneReader` and `firstWrites` contain inputs for the checks.
-/

namespace IsolationMonitoring.SingleSession

/-- An input with one session. Each list of operations is one transaction. -/
def session (L : List (List (Op ℕ ℕ))) : List (Arrival ℕ ℕ) := L.map fun ops => ⟨0, ⟨ops⟩⟩

/-- The verdict of the store checker. -/
def storeVerdict (l : List (Arrival ℕ ℕ)) : Bool := (storeChecker ℕ ℕ).verdictAfter l

/-- The verdicts of the search checker for the levels RA, CC, PC, SI, and SER. -/
def raToSerVerdicts (l : List (Arrival ℕ ℕ)) : List Bool :=
  [Level.ra, .cc, .pc, .si, .ser].map fun I => Reference.search I (History.ofTrace l)

/-- The verdict of the search checker for RC. -/
def rcVerdict (l : List (Arrival ℕ ℕ)) : Bool := Reference.search .rc (History.ofTrace l)

/-- Each read returns the last earlier write of its key. -/
def latestReads : List (Arrival ℕ ℕ) :=
  session [[.write 0 1, .write 1 5], [.read 0 1, .write 0 2], [.read 1 5, .read 0 2]]

/-- The last transaction reads an old value of key 0. RC permits this read. -/
def staleRead : List (Arrival ℕ ℕ) :=
  session [[.write 0 1, .write 1 5], [.read 0 1, .write 0 2], [.read 1 5, .read 0 1]]

/-- The last transaction reads key 0 from the second writer and key 1 from the first writer. The
second writer writes the two keys. RC does not permit these reads. -/
def staleSecondKey : List (Arrival ℕ ℕ) :=
  session [[.write 0 1, .write 1 1], [.write 0 2, .write 1 2], [.read 0 2, .read 1 1]]

/-- The reader is before the writer in the session. The input is clean, but it is not
writer-first. -/
def lateWriter : List (Arrival ℕ ℕ) := session [[.read 0 1], [.write 0 1]]

/-- The transaction reads its own later write. The input is clean, but it is not writer-first. -/
def selfRead : List (Arrival ℕ ℕ) := session [[.read 0 7, .write 0 7]]

/-- The read has no writer. The input is not clean. -/
def noWriter : List (Arrival ℕ ℕ) := session [[.read 0 7]]

/-! ### The store checker agrees with the search checker on clean inputs -/

#guard [latestReads, staleRead, staleSecondKey].all fun l => decide (Admissible.writerFirst l)
#guard [lateWriter, selfRead].all fun l =>
  decide (Targets.Clean l) && !decide (Admissible.writerFirst l)

#guard storeVerdict latestReads
#guard raToSerVerdicts latestReads = [true, true, true, true, true]

#guard !storeVerdict staleRead
#guard raToSerVerdicts staleRead = [false, false, false, false, false]
#guard rcVerdict staleRead

#guard !storeVerdict staleSecondKey
#guard raToSerVerdicts staleSecondKey = [false, false, false, false, false]
#guard !rcVerdict staleSecondKey

#guard !storeVerdict lateWriter
#guard raToSerVerdicts lateWriter = [false, false, false, false, false]

#guard !storeVerdict selfRead
#guard raToSerVerdicts selfRead = [false, false, false, false, false]

-- The input must be clean. A level ignores a read with no writer, but the store cannot run it.
#guard !decide (Targets.Clean noWriter)
#guard !storeVerdict noWriter
#guard raToSerVerdicts noWriter = [true, true, true, true, true]

/-- Three writers write the values 0, 1, and 2 to key 0, in this order. One transaction reads the
value `v`. The reader has the position `i`. The list contains the inputs for all `i` and `v`. -/
def oneReader : List (List (Arrival ℕ ℕ)) :=
  (List.range 4).flatMap fun i => (List.range 3).map fun v =>
    let ws : List (List (Op ℕ ℕ)) := (List.range 3).map fun u => [.write 0 u]
    session (ws.take i ++ [[.read 0 v]] ++ ws.drop i)

#guard oneReader.length = 12
#guard oneReader.all fun l => decide (Targets.Clean l)
#guard oneReader.all fun l => (raToSerVerdicts l).all fun b => b = storeVerdict l
#guard (oneReader.filter storeVerdict).length = 3

/-! ### The family of inputs for Read Committed -/

#guard pairValues (Nat.testBit 1) 2 = [1, 0, 2, 3]
#guard (Params.ofTrace (family 2 1)).ops = 4

-- After an input of the family, RC gives each bit of the index.
#guard (List.range 4).all fun m => (List.range 2).all fun i =>
  let l := family 2 m ++ [readPair (2 * i) (2 * i + 1)]
  decide (Admissible.writerFirst l) && (rcVerdict l == !m.testBit i)

/-! ### The families of inputs for the levels from RA to SER -/

#guard (Params.ofTrace (keyFamily 3 5)).ops = 5

-- After an input of the key family, the read of 0 from a key gives a bit of the index.
#guard (List.range 8).all fun m => (List.range 3).all fun k =>
  let l := keyFamily 3 m ++ [readOne k 0]
  decide (Admissible.writerFirst l) && rcVerdict l &&
    (raToSerVerdicts l).all fun b => b == !m.testBit k

-- After an input of the store family, only the read of the last value is correct.
#guard (List.range 3).all fun x => (List.range 3).all fun y =>
  let f : ℕ → ℕ := fun k => if k = 0 then x else y
  (List.range 2).all fun k => (List.range 3).all fun v =>
    let l := storeFamily 2 3 f ++ [readOne k v]
    decide (Admissible.writerFirst l) && (raToSerVerdicts l).all fun b => b == (v == f k)

/-! ### The checker with one state for two stores -/

/-- Writer-first inputs that start with a write of 0 or 1 to key 0. The list contains reads of the
first value, of a later value, and of an old value. -/
def firstWrites : List (List (Arrival ℕ ℕ)) :=
  [[[.write 0 1]], [[.write 0 1], [.read 0 1]], [[.write 0 1], [.write 0 0], [.read 0 1]],
    [[.write 0 1], [.write 0 0], [.read 0 0]], [[.write 0 1], [.write 0 2], [.read 0 2]],
    [[.write 0 1], [.write 0 2], [.read 0 1]], [[.write 0 0], [.write 0 1], [.read 0 0]],
    [[.write 0 0], [.write 0 1], [.read 0 1]]].map session

#guard firstWrites.all fun l => decide (Admissible.writerFirst l)
#guard firstWrites.all fun l => [Level.ra, .cc, .pc, .si, .ser].all fun I =>
  (sharedStateChecker I).verdictAfter l == Reference.search I (History.ofTrace l)
#guard (firstWrites.filter storeVerdict).length = 5

end IsolationMonitoring.SingleSession
