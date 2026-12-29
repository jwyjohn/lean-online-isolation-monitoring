module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Probes for the lower bounds in bits

In the first family, the two inputs differ in one read of key 1 in session 2. The probe reads
the old version of key 1. In the second family, session 1 reads version 0 or 1, then version 0.
The checks use saturation for CC and search for SI and SER. They also check the input conditions,
the number of versions and the staleness limit. In the third family, each of two keys has
a writer session. For all 16 relations on these keys and the other sessions, the checks use
CC saturation, the SI front checker and the SER checker. The last family has four window
orders and nine choices of snapshots. The tests check all 36 combinations. For fixed orders,
the tests also check the seven matrices that violate CC. With only the writer session,
four window orders and one failure require three bits.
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

/-- Check the limits and the verdicts of CC, SI and SER for two keys and two versions. -/
def checkProbe (S : ℕ) (w : List (Arrival ℕ ℕ)) (ok : Bool) : Bool :=
  decide (SI.Within 2 2 2 S w) &&
    (Reference.saturation .cc (ofTrace w) == ok) &&
    ((SI.Front.checker ℕ ℕ 2).verdictAfter w == ok) &&
    (SER.serChecker.verdictAfter w == ok)

/-- The four bits choose reads in sessions other than the writer of a key. -/
def checkSubsets (b : ℕ) : Bool :=
  let R := fun i j : Fin 2 => b.testBit (2 * i.val + j.val)
  let l := Subsets.input 3 R
  (List.finRange 2).all fun i => (List.finRange 2).all fun j =>
    checkProbe 3 (l ++ Subsets.probe (S := 3) i j) (!(R i j))

#guard (List.range 16).all checkSubsets

/-- Each bit reverses the two values of one key. -/
def orders (b : ℕ) (i : Fin 2) : Equiv.Perm (Fin 2) :=
  if b.testBit i.val then Equiv.swap 0 1 else Equiv.refl _

/-- Test the two reader sessions and a new session that checks the writer order. -/
def checkRounds (b : ℕ) (x y : Fin 3) : Bool :=
  let g := fun j : Fin 2 => if j = 0 then x else y
  let l := Rounds.snapshots (orders b) g
  checkProbe 3 l true && (List.finRange 2).all fun i =>
    checkProbe 4 (l ++ Rounds.orderProbe 2 i (0 : Fin 2) 1) (!b.testBit i.val) &&
      (List.finRange 2).all fun j =>
        let w := l ++ Rounds.probe (orders b) j i.val 2
        checkProbe 3 w (decide ((g j).val ≤ i.val))

#guard (List.range 4).all fun b =>
  (List.finRange 3).all fun x => (List.finRange 3).all (checkRounds b x)

/-- Key 1 cannot have a newer round than key 0 in one snapshot. -/
def checkMatrix (b : ℕ) : Bool :=
  let R := fun z i : Fin 2 => if b.testBit (2 * z.val + i.val) then (1 : Fin 2) else 0
  let ok := (List.finRange 2).all fun z => decide (R z 1 ≤ R z 0)
  checkProbe 3 (Rounds.matrix (orders 0) R) ok

#guard (List.range 16).all checkMatrix

#guard (List.range 2).all fun b =>
  let w := Rounds.chain (orders b) 4 ++ Rounds.orderProbe 0 (0 : Fin 2) (0 : Fin 2) 1
  [.cc, .pc, .si, .ser].all fun I => Reference.search I (ofTrace w) == (b == 0)

#guard
  let l := pair 0 ++ [⟨0, Sessions.read 0⟩]
  decide (SI.Within 2 1 2 1 l) &&
    [.cc, .pc, .si, .ser].all fun I => !Reference.search I (ofTrace l)

example : OnlineChecker.NeedsBits .si (Admissible.updateStale 2) (SI.Within 2 2 2 1) 3 :=
  needsBits_windows_snapshots_add_one (by decide) (by decide) le_rfl le_rfl le_rfl

end IsolationMonitoring.OptimalLowerBound
