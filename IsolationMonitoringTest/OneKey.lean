module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Executable checks of the one-key family

The reference checkers run on the inputs of `IsolationMonitoring/Monitoring/OneKey`. The checks
use three writers, each order of the writers, and each pair of values. A wrong result makes
`lake test` fail.

## Main definitions

* `OneKey.verdicts`, `OneKey.weakVerdicts`: the verdicts of the two reference checkers.
* `OneKey.orders`, `OneKey.pairs`: the six orders and the nine pairs of the values 0, 1, and 2.
* `OneKey.checkWrites`: the check of the inputs without a continuation.
* `OneKey.checkRcCont`: the check of the first continuation for two different values.
* `OneKey.checkRcContEqual`: the check of the first continuation for two equal values.
* `OneKey.checkRaCont`: the check of the second continuation for all pairs of values.
-/

namespace IsolationMonitoring.OneKey

/-- The verdicts of the search checker for the six levels, from RC to SER. -/
def verdicts (l : List (Arrival ℕ ℕ)) : List Bool :=
  Level.all.map fun I => Reference.search I (History.ofTrace l)

/-- The verdicts of the saturation checker for RC, RA, and CC. -/
def weakVerdicts (l : List (Arrival ℕ ℕ)) : List Bool :=
  [Level.rc, Level.ra, Level.cc].map fun I => Reference.saturation I (History.ofTrace l)

/-- The six orders of the values 0, 1, and 2. -/
def orders : List (List ℕ) := [0, 1, 2].permutations

/-- The nine pairs of the values 0, 1, and 2. -/
def pairs : List (ℕ × ℕ) := [0, 1, 2].flatMap fun v => [0, 1, 2].map fun v' => (v, v')

/-! ### The family of the permutations -/

#guard orders.length = 6
#guard order (Equiv.refl (Fin 3)) = [0, 1, 2]
#guard order (Equiv.swap (0 : Fin 3) 2) = [2, 1, 0]
#guard (Params.ofTrace (u (Equiv.swap (0 : Fin 3) 2))).ops = 3
#guard (Params.ofTrace (u (Equiv.swap (0 : Fin 3) 2))).keys = 1
#guard (Params.ofTrace (u (Equiv.swap (0 : Fin 3) 2))).sessions = 1

-- The empty input has no session and no key.
#guard (Params.ofTrace (u (Equiv.refl (Fin 0)))).sessions = 0
#guard (Params.ofTrace (u (Equiv.refl (Fin 0)))).keys = 0

/-! ### Two examples -/

#guard verdicts (writes [2, 0, 1] ++ rcCont 2 1) = [true, false, false, false, false, false]
#guard verdicts (writes [2, 0, 1] ++ rcCont 1 2) = [false, false, false, false, false, false]
#guard verdicts (writes [2, 0, 1] ++ raCont 2 1 3) = [true, true, true, true, true, true]
#guard verdicts (writes [2, 0, 1] ++ raCont 1 2 3) = [true, false, false, false, false, false]

/-! ### The admissible inputs -/

-- The writer of the value 3 does not arrive before the reader.
#guard !decide (OneKey (writes [2, 0, 1] ++ rcCont 2 3))

-- The first reader writes a value that session 0 also writes.
#guard !decide (OneKey (writes [2, 0, 1] ++ raCont 2 1 0))

-- The second continuation uses session 1.
#guard decide (OneKey (writes [2, 0, 1] ++ raCont 2 1 3))
#guard !decide (OneSession (writes [2, 0, 1] ++ raCont 2 1 3))

/-! ### Each order and each pair of values -/

/-- Without a continuation, each input is admissible and satisfies each level. -/
def checkWrites : Bool := orders.all fun p =>
  decide (OneSession (writes p)) &&
    verdicts (writes p) = [true, true, true, true, true, true]

/-- With the first continuation and `v ≠ v'`, RC holds if and only if `v` is before `v'`. -/
def checkRcCont : Bool := orders.all fun p =>
  (pairs.filter fun (v, v') => v ≠ v').all fun (v, v') =>
    let l := writes p ++ rcCont v v'
    decide (OneSession l) && (verdicts l).take 1 = [decide (ltOf p v v')] &&
      weakVerdicts l = (verdicts l).take 3

/-- With the first continuation and two equal values, RC holds. The value is not before itself. -/
def checkRcContEqual : Bool := orders.all fun p => [0, 1, 2].all fun v =>
  let l := writes p ++ rcCont v v
  decide (OneSession l) && !decide (ltOf p v v) && (verdicts l).take 1 = [true] &&
    weakVerdicts l = (verdicts l).take 3

/-- With the second continuation, RC holds, and RA to SER hold if and only if `v` is before
`v'`. -/
def checkRaCont : Bool := orders.all fun p => pairs.all fun (v, v') =>
  let l := writes p ++ raCont v v' 3
  let b := decide (ltOf p v v')
  decide (OneKey l) && verdicts l = [true, b, b, b, b, b] && weakVerdicts l = [true, b, b]

#guard checkWrites
#guard checkRcCont
#guard checkRcContEqual
#guard checkRaCont

end IsolationMonitoring.OneKey
