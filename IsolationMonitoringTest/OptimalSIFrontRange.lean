module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# SI checks for the value tags and the lower bounds

Compare the checker at depth two with SI search on each admissible prefix.
Compare its state with the packed state of the front checker. Test a read outside
the window separately. It violates the staleness condition.

For each of the three schedules, the rows of letters and the pairs of values,
check the limits on two inputs. Check that a common admissible continuation
separates them. Evaluate the bit bounds at small limits.
-/

namespace IsolationMonitoring.OptimalSIFrontRange

open History SI.Front Admissible

/-- Test the promise, the verdict and the state at each prefix. -/
def agrees (l : List (Arrival ℕ ℕ)) : Bool :=
  l.inits.all fun p =>
    let packed : Pair.pairChecker.State := ((checker ℕ ℕ 2).run p).map Pair.pack
    decide (updateStale 2 p) &&
    (Pair.pairChecker.verdictAfter p == Reference.search .si (ofTrace p)) &&
    decide (Pair.pairChecker.run p = packed)

/-- Session 0 writes the pair in two transactions. -/
def pair (x y : ℕ) : List (Arrival ℕ ℕ) :=
  [⟨0,⟨[.write 0 x]⟩⟩,updateProbe 0 0 x y]

/-- The two keys have different positions for the bit that separates their values. -/
def twoKeys : List (Arrival ℕ ℕ) :=
  [⟨0,⟨[.write 0 3,.write 1 1]⟩⟩,⟨0,⟨[.read 0 3,.read 1 1,.write 0 259,.write 1 0]⟩⟩]

#guard agrees (twoKeys ++ [readProbe 1 0 3, readProbe 1 1 0])
#guard Pair.pairChecker.verdictAfter (twoKeys ++ [readProbe 1 0 3, readProbe 1 1 0])
#guard agrees (twoKeys ++ [readProbe 1 0 259, readProbe 1 1 1])
#guard !Pair.pairChecker.verdictAfter (twoKeys ++ [readProbe 1 0 259, readProbe 1 1 1])
#guard agrees (twoKeys ++ [updateProbe 1 0 3 4])
#guard !Pair.pairChecker.verdictAfter (twoKeys ++ [updateProbe 1 0 3 4])
#guard agrees (twoKeys ++ [⟨1,⟨[.read 0 3,.read 0 259]⟩⟩])

/-- The last update removes 0 from the window. -/
def shifted := pair 0 1 ++ [updateProbe 0 0 1 2]

#guard agrees (shifted ++ [readProbe 1 0 1, readProbe 1 0 2])
#guard decide (noBlindOverwrite (shifted ++ [readProbe 1 0 0]))
#guard !decide (updateStale 2 (shifted ++ [readProbe 1 0 0]))
#guard agrees (pair 0 1) && agrees (pair 2 3)
#guard decide (Pair.pairChecker.run (pair 0 1) = Pair.pairChecker.run (pair 2 3))
#guard decide ((checker ℕ ℕ 2).run (pair 0 1) ≠ (checker ℕ ℕ 2).run (pair 2 3))

/-- The inputs meet the limits and satisfy SI. The probe is admissible on both.
Only the first extension satisfies SI. -/
def separates (d K V S : ℕ) (l r w : List (Arrival ℕ ℕ)) : Bool :=
  let c := checker ℕ ℕ d
  decide (SI.Within d K V S l ∧ SI.Within d K V S r) &&
    c.verdictAfter l && c.verdictAfter r &&
    decide (updateStale d (l ++ w) ∧ updateStale d (r ++ w)) &&
    c.verdictAfter (l ++ w) && !c.verdictAfter (r ++ w)

/-- Session 0 updates key 1 before or together with key 0. -/
def timed (i : Fin 2) := (timeSchedule (d := 2) (m := 1) fun _ _ => i).trace

#guard separates 2 2 2 1 (timed 0) (timed 1) [readProbe 1 1 1, readProbe 1 0 0]

/-- Read key 1 in the transaction that updates key 0 or in the next transaction. -/
def grouped (i : Fin 2) := (cutSchedule (B := 1) (m := 1) (S := 1) 2 fun _ _ => i).trace

#guard separates 2 2 2 1 (grouped 0) (grouped 1) [updateProbe 1 1 0 1, readProbe 1 0 0]

/-- Reuse both sessions in a second block. Vary its only choice. -/
def blocked (b : Bool) :=
  (blockSchedule (d := 2) (B := 2) (m := 1) fun i _ _ _ => i.val == 1 && b).trace

#guard separates 2 4 2 2 (blocked false) (blocked true) [readProbe 2 3 1, readProbe 2 2 0]

/-- Write a letter on either side of zero at one selected coordinate. -/
def letters (x y : Fin 2) :=
  Rows.trace (Rows.both (K := 1) (q := 1) (a := 1) (fun _ => x) Finset.univ (fun _ => y))

#guard separates 3 1 4 1 (letters 0 1) (letters 1 0) [readProbe 1 0 1, readProbe 1 0 0]
#guard separates 2 1 2 1 (pair 0 1) (pair 1 0) [readProbe 0 0 1]
#guard agrees (pair 0 1 ++ [readProbe 0 0 1]) && agrees (pair 1 0 ++ [readProbe 0 0 1])

#guard fewBits 2 16 1 == 24
#guard letterBits 5 16 17 == 2
#guard rangeBits 3 4 17 2 == 8
#guard Pair.tagBits 16 16 == 2
#guard Pair.lowerBits 2 16 5 == 8
#guard Pair.lowerBits 16 16 1 == 24
#guard chainBits 2 2 2 1 4 == 75

end IsolationMonitoring.OptimalSIFrontRange
