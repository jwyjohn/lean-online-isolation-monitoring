module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Executable checks for the vector times

The commands compare the executable counts with the values that the theorems of
`Monitoring/VectorTime` give. The theorems `changesFin_eq` and `totalChangesFin_eq` connect the
executable counts with the definitions.

## Main definitions

* `weakLevels`: the levels RC, RA, and CC.
* `vector I l t`: the entries of the vector time of `t` for the sessions 0, 1, and 2.
* `changedList I l a`: the entries that change when `a` arrives after the arrivals `l`.
* `allChangedList I l`: the different entries that change on the input `l`.
* `lateWriterInput`, `lateWriter`: an input in which a read arrives before its writer.
-/

namespace IsolationMonitoring.VectorTime

open History

/-- The three weak levels. -/
def weakLevels : List Level := [.rc, .ra, .cc]

/-! ### The family -/

#guard (family 2).map Arrival.sid = [0, 0, 1, 1, 2, 2]
#guard (List.range 5).all fun m => decide (Admissible.writerFirst (family m))
#guard (List.range 5).all fun m =>
  m = 0 ∨ Params.ofTrace (family m) = ⟨5 * m, 3 * m, 3, 2⟩
#guard Params.ofTrace (family 0) = ⟨0, 0, 0, 0⟩
#guard weakLevels.all fun I => (List.range 5).all fun m =>
  Reference.saturation I (ofTrace (family m))

/-! ### The six levels: PC, SI, and SER hold for `m = 1` and fail for `m = 2` -/

#guard Level.all.map (fun I => Reference.search I (ofTrace (family 1))) =
  [true, true, true, true, true, true]
#guard Level.all.map (fun I => Reference.search I (ofTrace (family 2))) =
  [true, true, true, false, false, false]

/-! ### The vector times -/

/-- The entries of the vector time of `t` for the sessions 0, 1, and 2. -/
def vector (I : Level) (l : List (Arrival ℕ ℕ)) (t : TxnId) : List ℕ :=
  (List.range 3).map fun s => vtimeFin (satEdges I (ofTrace l)) (ofTrace l) t s

#guard weakLevels.all fun I => vector I (input 3 3 1) ⟨0, 2⟩ = [2, 1, 0]
#guard weakLevels.all fun I => vector I (input 3 3 2) ⟨0, 2⟩ = [2, 2, 0]
#guard weakLevels.all fun I => vector I (input 3 3 2) ⟨2, 0⟩ = [1, 2, 0]
#guard weakLevels.all fun I => (ofTrace (input 3 3 2)).ids.all fun t =>
  vector I (input 3 3 2) t = (List.range 3).map (entry 2 t)

/-! ### The changes of one arrival and the total -/

#guard weakLevels.all fun I => changesFin I (input 2 0 0) (arrA 2) = 0
#guard weakLevels.all fun I => changesFin I (input 3 1 0) (arrB 1) = 0
#guard weakLevels.all fun I => (List.range 3).all fun i =>
  changesFin I (input 3 3 i) (arrC i) = 3 + i
#guard weakLevels.all fun I => (List.range 5).all fun m =>
  totalChangesFin I (family m) = m ^ 2 + m * (m - 1) / 2

/-! ### The different entries that change

One entry can change at many arrivals. For `m = 2`, there are five entry changes and three different
entries. -/

/-- The entries that change when `a` arrives after the arrivals `l`. Each entry is a triple: the
session of the transaction, its position, and the column. -/
def changedList (I : Level) (l : List (Arrival ℕ ℕ)) (a : Arrival ℕ ℕ) : List (ℕ × ℕ × ℕ) :=
  let H := ofTrace l
  let H' := ofTrace (l ++ [a])
  let E := satEdges I H
  let E' := satEdges I H'
  ((H.ids ×ˢ List.range H'.numSessions).filter fun p =>
    vtimeFin E H p.1 p.2 ≠ vtimeFin E' H' p.1 p.2).map fun p => (p.1.sid, p.1.idx, p.2)

/-- The different entries that change on the input `l`. -/
def allChangedList (I : Level) (l : List (Arrival ℕ ℕ)) : List (ℕ × ℕ × ℕ) :=
  ((List.finRange l.length).flatMap fun i : Fin l.length =>
    changedList I (l.take i) l[i]).eraseDups

#guard weakLevels.all fun I => changedList I (input 2 2 0) (arrC 0) = [(0, 0, 1), (0, 1, 1)]
#guard weakLevels.all fun I =>
  changedList I (input 2 2 1) (arrC 1) = [(0, 0, 1), (0, 1, 1), (2, 0, 1)]
#guard weakLevels.all fun I => totalChangesFin I (family 2) = 5
#guard weakLevels.all fun I => (List.range 5).all fun m =>
  (allChangedList I (family m)).length = 2 * m - 1

/-! ### An input that is not writer-first

The old history has one transaction and one session. The read of the old transaction arrives before
its writer. The new transaction adds a session, and two entries change. Thus the bound of
`changes_le` uses the sessions of the new history. -/

/-- A transaction that reads a value whose writer arrives later. -/
def lateWriterInput : List (Arrival ℕ ℕ) := [⟨0, ⟨[.read 0 7, .write 1 1]⟩⟩]

/-- The late writer. -/
def lateWriter : Arrival ℕ ℕ := ⟨1, ⟨[.read 1 1, .write 0 7]⟩⟩

#guard (ofTrace (lateWriterInput ++ [lateWriter])).Differentiated
#guard ¬ Admissible.writerFirst (lateWriterInput ++ [lateWriter])
#guard (ofTrace lateWriterInput).numTxns * (ofTrace lateWriterInput).numSessions = 1
#guard weakLevels.all fun I => changesFin I lateWriterInput lateWriter = 2

end IsolationMonitoring.VectorTime
