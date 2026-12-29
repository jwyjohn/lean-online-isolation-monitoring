module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Probes for the lower bounds in bits

In the first family, the two inputs differ in one read of key 1 in session 2. The probe reads
the old version of key 1. In the second family, session 1 reads version 0 or 1, then version 0.
The checks use saturation for CC and search for SI and SER. They also check the input conditions,
the number of versions and the staleness limit.
-/

namespace IsolationMonitoring.OptimalLowerBound

open History Optimal Optimal.LowerBound

/-- Session 2 reads key 0 and can also read key 1. Session 3 reads key 1. -/
def sample (both : Bool) : List (Arrival ℕ ℕ) :=
  input (m := 2) (fun i j => i == j || (both && j == 0))

/-- The two reference verdicts after the probe in session 2. -/
def verdicts (both : Bool) : Bool × Bool :=
  let H := ofTrace (sample both ++ probe (m := 2) 1 0)
  (Reference.saturation .cc H, Reference.search .ser H)

#guard verdicts false = (true, true)
#guard verdicts true = (false, false)
#guard [false, true].all fun both =>
  let l := sample both
  let w := l ++ probe (m := 2) 1 0
  Reference.search .ser (ofTrace l) &&
    decide (Admissible.noBlindOverwrite w ∧ Bounded 4 w ∧ numVersions l = 4)

/-- Session 1 reads `v` and then 0. Session 2 reads 1. -/
def sessionProbe (v : Fin 2) : List (Arrival ℕ ℕ) :=
  Sessions.input (m := 2) (fun j => if j = 0 then v else 1) ++
    Sessions.probe (m := 2) (d := 2) 0 0

#guard (List.finRange 2).all fun v =>
  let w := sessionProbe v
  let H := ofTrace w
  let ok := v == 0
  decide (SI.Within 2 1 2 3 w ∧ ¬ Admissible.updateStale 1 w) &&
    (Reference.saturation .cc H == ok) && (Reference.search .si H == ok) &&
    (Reference.search .ser H == ok)

end IsolationMonitoring.OptimalLowerBound
