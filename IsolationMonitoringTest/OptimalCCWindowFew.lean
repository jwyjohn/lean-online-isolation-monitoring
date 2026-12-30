module

public import IsolationMonitoring
public import IsolationMonitoringTest.Staleness
meta import IsolationMonitoring
meta import IsolationMonitoringTest.Staleness

/-!
# CC window checks with few sessions

Check the name limits and the verdicts of reference saturation and the window checker.
For each family, test the same probe on two different inputs.
Check the formulas for the chain code and the lower bounds.
-/

namespace IsolationMonitoring.Optimal.CC.Window.Few

open History SI.Front

/-- Both inputs meet the limits and satisfy CC. Both extensions are admissible.
Only the first extension satisfies CC. -/
def separates (d K V S : ℕ) (l r w : List (Arrival ℕ ℕ)) : Bool :=
  let check (p : List (Arrival ℕ ℕ)) (b : Bool) :=
    Staleness.isStale d p && (Reference.saturation .cc (ofTrace p) == b) &&
      ((windowChecker d).verdictAfter p == b)
  decide (NamesBelow S K V l ∧ NamesBelow S K V r) &&
    check l true && check r true && check (l ++ w) true && check (r ++ w) false

/-- Session 0 writes the two values in the order of the permutation. -/
def ordered (p : Equiv.Perm (Fin 2)) :=
  LowerBound.Rounds.chain (fun _ : Fin 1 => p) 2

#guard separates 2 1 2 1 (ordered (Equiv.refl _)) (ordered (Equiv.swap 0 1))
  (LowerBound.Rounds.orderProbe 0 (0 : Fin 1) (0 : Fin 2) 1)

/-- Session 0 updates key 1 before or together with key 0. -/
def timed (t : Fin 2) := (timeSchedule (d := 2) (m := 1) fun _ _ => t).trace

#guard separates 2 2 2 1 (timed 0) (timed 1) [readProbe 1 1 1,readProbe 1 0 0]

/-- Both blocks use sessions 0 and 1. The choice in the second block varies. -/
def blocked (hit : Bool) :=
  (blockSchedule (d := 2) (B := 2) (m := 1) fun i _ _ _ => i.val == 1 && hit).trace

#guard separates 2 4 2 2 (blocked false) (blocked true) [readProbe 2 3 1,readProbe 2 2 0]
#guard separates 2 4 3 2 (blocked false) (blocked true) [readProbe 2 3 1,readProbe 2 2 0]

/-- Session 0 writes two different rows. The second row overwrites both keys. -/
def pair (x y : ℕ) :=
  [blind (fun _ : Fin 2 => x),blind (fun k : Fin 2 => if k.val = 0 then y else 2)]

#guard separates 2 2 3 1 (pair 0 1) (pair 1 0) [readProbe 0 0 1]

/-- The two letters occur on opposite sides of the common value zero. -/
def letters (x y : Fin 2) :=
  Rows.trace (Rows.both (K := 1) (q := 1) (a := 1) (fun _ => x) Finset.univ (fun _ => y))

#guard separates 3 1 4 1 (letters 0 1) (letters 1 0) [readProbe 1 0 1,readProbe 1 0 0]

/-- For target 0, use choice `c` for value 0. The two other values use
group 0. All other targets skip all writes. -/
def choices (c : Fin 3) : Few.Writes 3 3 2 :=
  fun (j,r) => if j.val = 0 then if r.val = 0 then c else 0 else 2

#guard chosen (w := 2) (choices 0) (0,0) 0
#guard !chosen (w := 2) (choices 1) (0,0) 0
#guard joint (w := 2) (choices 0) (0,0) == SingleSession.writeFun [0,3] (fun _ => 0)
#guard separates 3 6 3 1 (jointInput 2 (choices 1)) (jointInput 2 (choices 0))
  (jointProbe 3 ((0,0) : Tags.Source 3 2) 0)

/-- The optional write of key 4 occurs before two other writes of that key. -/
def expired (hit : Bool) :=
  jointInput 1 (m := 4) (n := 3) (q := 1) fun (j,r) =>
    if j.val == 0 && (hit || r.val != 0) then 0 else 1

#guard Staleness.versions (expired true) 4 == [2,1,0]
#guard Staleness.versions (expired false) 4 == [2,1]
#guard separates 2 8 3 1 (expired false) (expired true)
  (jointProbe 3 ((0,0) : Tags.Source 4 1) 0)

#guard Few.chainBits 2 2 2 1 4 == 93
#guard Few.chainBits 2 2 3 2 3 == 237
#guard Few.liveBits 2 2 3 2 2 == 305
#guard Few.sparseBits 2 2 2 1 4 2 1 == 185
#guard Few.fewBits 3 2 1 == 4
#guard Few.fewBits 2 16 1 == 24
#guard Few.fewBits 3 16 16 == 128
#guard Few.nameBits 2 1 64 == 1
#guard Few.nameBits 5 16 17 == 3
#guard Few.writeBits 2 16 3 == 24
#guard Few.writeBits 2 16 20 == 64
#guard Few.rangeBits 2 16 4 1 == 32
#guard Few.rangeBits 2 16 20 1 == 64
#guard Few.rangeBits 3 1 4 1 == 2

end IsolationMonitoring.Optimal.CC.Window.Few
