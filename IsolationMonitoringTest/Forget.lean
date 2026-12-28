module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Executable checks for dead values

## Main definitions

* `Forget.verdicts l`: the verdicts of the search checker for the six levels, from RC to SER.
* `Forget.written l`: the pairs of a key and a value that have a writer after the input `l`.
* `Forget.readerReads l a`: the reads of the new arrival `a` in the abstract history.
* `Forget.keepsVerdicts l s`: at least one written value exists. For each written pair, the added
  reader in session `s` has one resolved read. The extension is writer-first and preserves all six
  verdicts.
* `Forget.threeWrites`: one session writes the key `x` three times.
* `Forget.orderProbe`: two transactions that find the order of the writes `0` and `1`.

## Kinds of checks

* Checks of the helper definitions: the list of the written values, the verdicts of an input with
  no reader, and the reads of a new arrival. One check shows that `keepsVerdicts` is `false` for an
  input with no written value.
* A reader in a new session: `keepsVerdicts` is `true` for five inputs.
* A reader in the old session: the verdicts of a read of an overwritten value and of the last
  value.
* Two continuations that separate two inputs: the verdicts after each of the two inputs.
-/

namespace IsolationMonitoring.Forget

open History Examples

/-- The verdicts of the search checker for the six levels, from RC to SER. -/
def verdicts (l : List (Arrival ℕ ℕ)) : List Bool :=
  Level.all.map fun I => Reference.search I (ofTrace l)

/-- The keys and the values that have a writer after the input `l`, each pair one time. -/
def written (l : List (Arrival ℕ ℕ)) : List (ℕ × ℕ) :=
  (l.flatMap fun a => a.txn.writeKeys.filterMap fun k =>
    (a.txn.lastWrite k).map (Prod.mk k)).dedup

/-- The reads of the arrival `a` after the input `l`, each with its writer. A read with no writer
is not in this list. -/
def readerReads (l : List (Arrival ℕ ℕ)) (a : Arrival ℕ ℕ) : List (ℕ × TxnId) :=
  (ofTrace (l ++ [a])).toAbs.reads ((ofTrace l).nextId a.sid)

/--
The input has a written value. For each written value, a reader in the session `s` has one read
with a writer. The longer input is writer-first, and it has the same six verdicts.
-/
def keepsVerdicts (l : List (Arrival ℕ ℕ)) (s : ℕ) : Bool :=
  !(written l).isEmpty && (written l).all fun kv =>
    (readerReads l (reader s kv.1 kv.2)).length = 1 &&
      decide (Admissible.writerFirst (l ++ [reader s kv.1 kv.2])) &&
        verdicts (l ++ [reader s kv.1 kv.2]) = verdicts l

/-- One session writes the key `x` three times. -/
def threeWrites : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[wt x 0]⟩⟩, ⟨0, ⟨[wt x 1]⟩⟩, ⟨0, ⟨[wt x 2]⟩⟩]

/-- The first transaction reads `0` and writes the keys `x` and `y`. The second transaction reads
the new `y` and then the value `1` of `x`. -/
def orderProbe : List (Arrival ℕ ℕ) :=
  [⟨1, ⟨[rd x 0, wt x 4, wt y 4]⟩⟩, ⟨1, ⟨[rd y 4, rd x 1]⟩⟩]

/-! ### The helper definitions -/

#guard written threeWrites = [(x, 0), (x, 1), (x, 2)]
#guard written lostUpdate.arrivals = [(x, 0), (y, 0), (x, 1), (x, 2)]
#guard written [⟨0, ⟨[wt x 0, wt x 1]⟩⟩] = [(x, 1)]
#guard verdicts threeWrites = [true, true, true, true, true, true]
#guard readerReads threeWrites (reader 1 x 1) = [(x, ⟨0, 1⟩)]
#guard readerReads threeWrites (reader 1 x 7) = []
#guard !keepsVerdicts [reader 0 x 0] 1

/-! ### A reader in a new session keeps the verdicts -/

#guard keepsVerdicts threeWrites 1
#guard keepsVerdicts fracturedRead.arrivals 3
#guard keepsVerdicts lostUpdate.arrivals 3
#guard keepsVerdicts writeSkew.arrivals 3
#guard keepsVerdicts causalityViolation.arrivals 4

/-! ### A reader in the old session: an overwritten value is dead from RA to SER -/

#guard verdicts (threeWrites ++ [reader 0 x 0]) = [true, false, false, false, false, false]
#guard verdicts (threeWrites ++ [reader 0 x 1]) = [true, false, false, false, false, false]
#guard verdicts (threeWrites ++ [reader 0 x 2]) = [true, true, true, true, true, true]

/-! ### The continuation that shows if a value has a writer -/

#guard verdicts ([⟨0, ⟨[wt x 0]⟩⟩] ++ [overwriter 0 x 0 9, staleReader 1 x 9 0]) =
  [false, false, false, false, false, false]
#guard verdicts ([⟨0, ⟨[wt x 1]⟩⟩] ++ [overwriter 0 x 0 9, staleReader 1 x 9 0]) =
  [true, true, true, true, true, true]

/-! ### The continuation that shows the order of two writes -/

#guard verdicts (twoWrites 0 1 ++ orderProbe) = [true, true, true, true, true, true]
#guard verdicts (twoWrites 1 0 ++ orderProbe) = [false, false, false, false, false, false]
#guard !decide (Targets.Clean (twoWrites 2 3 ++ orderProbe))

end IsolationMonitoring.Forget
