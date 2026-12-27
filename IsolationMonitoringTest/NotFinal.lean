module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Executable checks for the violating extension

Each `#guard` command runs an executable definition on small inputs. There are two types of
checks. A verdict check runs the reference search checker for the six levels and compares one or
more of the verdicts. An assumption check runs the decision procedure of one or more of these
predicates: `Admissible.writerFirst`, `Admissible.prefixResolved`, and `History.Differentiated`.
A wrong result makes `lake test` fail.

## Main definitions

* `traceVerdicts l`: the verdicts of the search checker for the six levels after the arrivals `l`.
* `oneRead`: two sessions. The second session reads the value of the first session.
* `oldRead`: one writer session with two versions of a key. A second session reads the old version.
* `selfRead`: one transaction that reads a value and then writes the same value.
* `violated`: the extension of the empty input.
* `repeatedWrite`: `violated` and one more transaction that writes a value again. The history is
  not differentiated.
-/

namespace IsolationMonitoring.NotFinal

/-- The verdicts of the search checker for the six levels, from RC to SER, after the arrivals. -/
def traceVerdicts (l : List (Arrival ℕ ℕ)) : List Bool :=
  Level.all.map fun I => Reference.search I (History.ofTrace l)

/-- Two sessions. The second session reads the value that the first session wrote. -/
def oneRead : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1]⟩⟩, ⟨1, ⟨[.read 0 1, .write 1 1]⟩⟩]

/-- One writer session with two versions of key `0`. A second session reads the old version. -/
def oldRead : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1]⟩⟩, ⟨0, ⟨[.write 0 2]⟩⟩, ⟨1, ⟨[.read 0 1]⟩⟩]

/-- One transaction that reads a value and then writes the same value. -/
def selfRead : List (Arrival ℕ ℕ) := [⟨0, ⟨[.read 0 7, .write 0 7]⟩⟩]

/-- The extension of the empty input, in the sessions `1` and `2`. -/
def violated : List (Arrival ℕ ℕ) := extension 0 1 2 1 2

/-- The input `violated` and one more transaction. The transaction writes the value `2` again. -/
def repeatedWrite : List (Arrival ℕ ℕ) := violated ++ [⟨0, ⟨[.write 0 2]⟩⟩]

/-! ### The verdicts before the extension -/

#guard traceVerdicts [] = [true, true, true, true, true, true]
#guard traceVerdicts oneRead = [true, true, true, true, true, true]
#guard traceVerdicts oldRead = [true, true, true, true, true, true]
#guard traceVerdicts Examples.writeSkew.arrivals = [true, true, true, true, true, false]

/-! ### The extension in two new sessions violates each level -/

#guard [[], oneRead, oldRead, Examples.writeSkew.arrivals].all fun l =>
  traceVerdicts (l ++ extension 0 900 901 7 8) = [false, false, false, false, false, false]

/-! ### The extension in sessions of the input violates each level -/

#guard [oneRead, oldRead].all fun l => [(0, 1), (1, 0), (0, 0)].all fun s =>
  traceVerdicts (l ++ extension 0 900 901 s.1 s.2) = [false, false, false, false, false, false]

/-! ### The first two arrivals of the extension do not violate a level -/

#guard [[], oneRead, oldRead].all fun l =>
  traceVerdicts (l ++ (extension 0 900 901 7 8).take 2) = [true, true, true, true, true, true]

/-! ### The inputs and the extended inputs are writer-first -/

#guard [[], oneRead, oldRead, Examples.writeSkew.arrivals].all fun l =>
  Admissible.writerFirst l ∧ Admissible.writerFirst (l ++ extension 0 900 901 7 8)

/-! ### An input that satisfies only the weaker assumption, before and after the extension -/

#guard [selfRead, selfRead ++ extension 0 900 901 7 8].all fun l =>
  Admissible.prefixResolved l ∧ ¬ Admissible.writerFirst l

/-! ### A repeated write can remove a violation

The input `violated` is writer-first and violates each level. In `repeatedWrite`, one more
transaction writes the value `2` again. This history is not differentiated, and it satisfies Read
Committed. -/

#guard Admissible.writerFirst violated
#guard traceVerdicts violated = [false, false, false, false, false, false]
#guard ¬ (History.ofTrace repeatedWrite).Differentiated
#guard (traceVerdicts repeatedWrite).head? = some true

end IsolationMonitoring.NotFinal
