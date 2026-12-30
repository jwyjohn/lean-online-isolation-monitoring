module

public import IsolationMonitoring
public import IsolationMonitoringTest.Staleness
meta import IsolationMonitoring
meta import IsolationMonitoringTest.Staleness

/-!
# Checks of blind overwrites at depth two

Test the two update checkers on a read that permits the reverse commit order.
Check the name limits, the admissibility of both extensions and the results of the
search for each family. Test one pair after the first value leaves the window.
-/

namespace IsolationMonitoring.Optimal.Blind

open History CC.Window CC.Window.Few SingleSession

#guard Staleness.isStale 2 reverseOrder && decide (NamesBelow 2 1 2 reverseOrder)
#guard !decide (Admissible.noBlindOverwrite reverseOrder)
#guard Reference.search .si (ofTrace reverseOrder)
#guard Reference.search .ser (ofTrace reverseOrder)
#guard !(SI.Front.allDepthChecker 2).verdictAfter reverseOrder
#guard !(SER.Window.allDepthChecker 2).verdictAfter reverseOrder

/-- The two inputs meet the name limits and satisfy SER. The extensions are admissible.
The first satisfies SER. The second violates level `I`. -/
def separates (I : Level) (S K V : ℕ) (l r w : List (Arrival ℕ ℕ)) : Bool :=
  let check := fun p => Staleness.isStale 2 p && Reference.search .ser (ofTrace p)
  decide (NamesBelow S K V l ∧ NamesBelow S K V r) &&
    check l && check r && check (l ++ w) && Staleness.isStale 2 (r ++ w) &&
    !Reference.search I (ofTrace (r ++ w))

/-- Session 0 writes two constant rows. -/
def pair (K x y : ℕ) := [blind (fun _ : Fin K => x), blind (fun _ : Fin K => y)]

#guard separates .cc 1 1 2 (pair 1 0 1) (pair 1 1 0) [readOne 0 1]
#guard separates .cc 1 2 3 (pair 2 0 1) (pair 2 1 0) [readOne 1 1]

/-- The first source writes target 0 exactly when `hit` holds. -/
def targets (hit : Bool) :=
  jointInput 1 (m := 2) (n := 2) (q := 1) fun (j,r) =>
    if j.val == 0 && (hit || r.val != 0) then 0 else 1

#guard separates .cc 1 4 2 (targets false) (targets true)
  (jointProbe 2 ((0,0) : Tags.Source 2 1) 0)

#guard separates .si 2 1 3 (expired false) (expired true) expiredProbe
#guard Reference.search .cc (ofTrace (expired true ++ expiredProbe))
#guard (windowChecker 2).run (expired false) = (windowChecker 2).run (expired true)
#guard [true,false].all fun u => Staleness.versions (expired u) 0 == [2,1,0]

end IsolationMonitoring.Optimal.Blind
