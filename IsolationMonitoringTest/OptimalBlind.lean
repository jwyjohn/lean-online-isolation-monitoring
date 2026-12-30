module

public import IsolationMonitoring
public import IsolationMonitoringTest.Staleness
meta import IsolationMonitoring
meta import IsolationMonitoringTest.Staleness

/-!
# Checks of blind overwrites

Test the two update checkers on a read that permits the reverse commit order.
Check the name limits, the admissibility of both extensions and the results of the
search for each family. Test one pair after the first value leaves the window.
Compare the checker for SI and SER with the reference search. Use all session
assignments to short inputs with values numbered by the order of the writes.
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

/-- Compare both verdicts with the reference search. -/
def agrees (l : List (Arrival ℕ ℕ)) : Bool :=
  [Level.si,.ser].all fun I => (checker I).verdictAfter l == Reference.search I (ofTrace l)

/-- The actions on key `k`. A write uses the next value below `V`.
A read can use either of the last two values. -/
def choices (l : List (Arrival ℕ ℕ)) (V k : ℕ) : List (List (Op ℕ ℕ)) :=
  let vs := Staleness.versions l k
  let reads := (vs.take 2).map fun v => [Op.read k v]
  let w := Op.write k vs.length
  [[]] ++ reads ++ if vs.length < V then [[w]] ++ reads.map (· ++ [w]) else []

/-- Extend `l` by at most the specified number of transactions. Use all combinations
of the actions at the keys below `K` and all sessions below `S`. -/
def small (K V S : ℕ) (l : List (Arrival ℕ ℕ)) : ℕ → List (List (Arrival ℕ ℕ))
  | 0 => [l]
  | n+1 =>
    let rows := (List.range K).foldr (fun k r =>
      (choices l V k).flatMap fun o => r.map (o ++ ·)) ([[]] : List (List (Op ℕ ℕ)))
    l :: (List.range S).flatMap fun s =>
      rows.flatMap fun os => small K V S (l ++ [⟨s,⟨os⟩⟩]) n

#guard (small 2 2 2 [] 3).length == 3353
#guard (small 1 3 2 [] 4).length == 2157
#guard (small 2 2 2 [] 3).all fun l => Staleness.isStale 2 l && agrees l
#guard (small 1 3 2 [] 4).all fun l => Staleness.isStale 2 l && agrees l
#guard agrees reverseOrder && agrees SER.writeSkew
#guard [true,false].all fun u => agrees (expired u) && agrees (expired u ++ expiredProbe)
#guard (checker .si).verdictAfter SER.writeSkew && !(checker .ser).verdictAfter SER.writeSkew

/-- A read of the third version from the end. Session 7 also reads its own write. -/
def deep : List (Arrival ℕ ℕ) :=
  [⟨7,⟨[.write 5 4,.read 5 4,.write 5 3]⟩⟩, ⟨3,⟨[.write 5 8]⟩⟩,
    ⟨9,⟨[.write 5 2]⟩⟩, ⟨9,⟨[.read 5 3,.read 5 3]⟩⟩]

#guard Staleness.isStale 3 deep && !Staleness.isStale 2 deep && agrees deep
#guard touched ⟨[.write 5 4,.read 5 4,.write 5 3]⟩ = {(5,3)}
#guard sources (ofTrace reverseOrder) ⟨1,1⟩ = {(0,0),(0,1)}
#guard (State.empty.step ⟨0,⟨[.write 0 0]⟩⟩).domain = {(0,0)}

/-- The tables for the input that permits reverse order. -/
def tables : State := (checker .si).run reverseOrder

#guard tables.past 1 = {(0,0),(0,1)}
#guard tables.entries == [(0,0),(0,1)]
#guard tables.Valid .ser (fun v => 1 - v.2)
#guard ¬ tables.Valid .si Prod.snd
#guard tables.search .si 2 (fun _ => 0) tables.entries && tables.accepts .ser
/-- Session 1 reads value 0 one hundred more times. -/
def repeated : List (Arrival ℕ ℕ) := reverseOrder ++ List.replicate 100 ⟨1,⟨[.read 0 0]⟩⟩

#guard (checker .si).run repeated = (checker .si).run reverseOrder
#guard bits 1 3 2 == 42
#guard compactBits 3 1 2 1 == 26
#guard upper 2 1 3 2 == 42
#guard upper 2 1 16 1 == 496
#guard jointBits 2 6 3 == 9
#guard lower 2 6 3 1 == 9

/-- Session 0 writes two values in the order of `π`. -/
def ordered (π : Equiv.Perm (Fin 2)) :=
  LowerBound.Rounds.chain (fun _ : Fin 1 => π) 2

#guard Staleness.isStale 1 (ordered (Equiv.refl _))
#guard Staleness.isStale 1 (ordered (Equiv.swap 0 1))
#guard separates .cc 1 1 2 (ordered (Equiv.refl _)) (ordered (Equiv.swap 0 1))
  (LowerBound.Rounds.orderProbe 0 (0 : Fin 1) (0 : Fin 2) 1)

end IsolationMonitoring.Optimal.Blind
