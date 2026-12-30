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
Compare both SI and SER checkers with the reference search. Use all session
assignments to short inputs with values numbered by the order of the writes.
Check the gap and position probes, the lag code sizes and the choices retained
in the lag tables.
-/

namespace IsolationMonitoring.Optimal.Blind

open History CC.Window CC.Window.Few SingleSession

example :
    (IsolationMonitoring.Optimal.Canonical.checker .si
      (Admissible.stale 2 : List (Arrival ℕ ℕ) → Prop)).Monitors .si
      (Admissible.stale 2) :=
  IsolationMonitoring.Optimal.Canonical.monitors .si
    (Admissible.stale 2 : List (Arrival ℕ ℕ) → Prop)

example :
    (IsolationMonitoring.Optimal.Canonical.checker .ser
      (Admissible.stale 2 : List (Arrival ℕ ℕ) → Prop)).WithinFactor
      .ser (Admissible.stale 2)
      (fun p : {p : ℕ × ℕ × ℕ // 1 ≤ p.1 ∧ 4 ≤ p.2.1 ∧ 2 ≤ p.2.2} =>
        CC.Window.All.Within 2 p.val.2.1 p.val.2.2 p.val.1) 362 0 :=
  IsolationMonitoring.Optimal.Blind.Canonical.withinFactor
    (I := .ser) (d := 2) (by decide) (by decide)

#guard Staleness.isStale 2 reverseOrder && decide (NamesBelow 2 1 2 reverseOrder)
#guard !decide (Admissible.noBlindOverwrite reverseOrder)
#guard Reference.search .si (ofTrace reverseOrder)
#guard Reference.search .ser (ofTrace reverseOrder)
#guard !(SI.Front.allDepthChecker 2).verdictAfter reverseOrder
#guard !(SER.Window.allDepthChecker 2).verdictAfter reverseOrder

example : (checker .si).verdictAfter reverseOrder = true := by decide +kernel
example : (checker .ser).verdictAfter reverseOrder = true := by decide +kernel
example : (checker .ser).verdictAfter
    [⟨0,⟨[.write 1 0,.write 0 0]⟩⟩] = true := by decide +kernel
example : (checker .si).verdictAfter
    [⟨0,⟨[.write 0 0]⟩⟩,⟨0,⟨[.write 0 1]⟩⟩,
      ⟨0,⟨[.read 0 0]⟩⟩] = false := by decide +kernel
example : (checker .ser).run [⟨0,⟨[.write 0 0]⟩⟩,⟨1,⟨[.write 1 0]⟩⟩] =
    (checker .ser).run [⟨1,⟨[.write 1 0]⟩⟩,⟨0,⟨[.write 0 0]⟩⟩] := by decide +kernel
example : (Lag.checker 2 .si).verdictAfter reverseOrder = true := by decide +kernel
example : (Lag.checker 2 .si).run
    [⟨0,⟨[.write 0 0]⟩⟩,⟨1,⟨[.write 1 0]⟩⟩] =
    (Lag.checker 2 .si).run
      [⟨1,⟨[.write 1 0]⟩⟩,⟨0,⟨[.write 0 0]⟩⟩] := by decide +kernel

#guard
  let t : State := (checker .ser).run
    [⟨0,⟨[.write 0 0]⟩⟩,⟨1,⟨[.write 1 0,.read 1 0,.write 1 1,.read 0 0]⟩⟩]
  t = ⟨{(0,0,0),(1,0,0),(1,1,1)}, {((0,0),0,0),((1,1),1,1)}, {((0,0),1,1)},
    {((0,0),0,0)}, {((0,0),1,1)}⟩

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

/-- Compare both checkers with the reference search for SI and for SER at depth `d`. -/
def agrees (l : List (Arrival ℕ ℕ)) (d : ℕ := 2) : Bool :=
  [Level.si,.ser].all fun I =>
    let ref := Reference.search I (ofTrace l)
    (checker I).verdictAfter l == ref && (Lag.checker d I).verdictAfter l == ref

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

#guard Staleness.isStale 3 deep && !Staleness.isStale 2 deep && agrees deep 3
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
def repeated : List (Arrival ℕ ℕ) :=
  reverseOrder ++ List.replicate 100 ⟨1,⟨[.read 0 0]⟩⟩

#guard (checker .si).run repeated = (checker .si).run reverseOrder
#guard (Lag.checker 2 .si).run repeated = (Lag.checker 2 .si).run reverseOrder
#guard Lag.shift {0} (0,2) = (0,3) ∧ Lag.shift {1} (0,2) = (0,2)
#guard ((Lag.checker 3 .si).run
    [⟨0,⟨[.write 0 0,.write 0 1]⟩⟩,⟨0,⟨[.write 0 2]⟩⟩] : Finset Cell × State).1 =
  {((0,2),0),((0,1),1)}
#guard Lag.reads {((0,4),1),((0,9),0)} ⟨[.read 0 4]⟩ = {(0,1)}
#guard Lag.record State.empty 1 ∅ {(0,0)} = State.empty.step ⟨1,⟨[.write 0 0]⟩⟩
#guard (Lag.advance tables 1 {(0,1)} {0}).update = {((0,2),(0,0))}
#guard (Lag.rename tables (fun x => (x.1,1-x.2))).observed = {((0,1),(0,1)),((0,0),(0,1))}
#guard ((Lag.checker 2 .si).run (expired true) : Finset Cell × State).1 =
  {((0,2),0),((0,1),1)}
#guard ((Lag.checker 2 .si).run (expired true) : Finset Cell × State).2.update =
  {((0,2),(0,1))}
#guard Lag.bits 2 1 3 2 == 56
#guard Lag.blockBits 2 2 == 8 && Lag.blockBits 16 1 == 160
#guard Lag.packedBits 2 1 3 2 == 53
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

/-- The four vectors of length two. -/
def vectors : List (Fin 2 → Bool) :=
  [fun _ => false,fun i => i == 1,fun i => i == 0,fun _ => true]

#guard Slots.select 2 false == 0 && Slots.select 2 true == 1
#guard Slots.letter (fun _ : Fin 2 => false) 1 == 1
#guard Slots.initial.txn.lastWrite 3 == some 0
#guard (Slots.row (fun _ : Fin 2 => false) 1).txn.extReads == [(0,1),(2,1)]
#guard (Slots.put (fun _ : Fin 2 => false) 1).txn.lastWrite 3 == some 4
#guard Slots.input (fun _ : Fin 0 => false) = [Slots.initial]
#guard Slots.probe (fun _ : Fin 0 => true) = []
#guard vectors.all fun f =>
  let l := Slots.input f
  Staleness.isStale 1 l && decide (NamesBelow 1 4 3 l) && Reference.search .ser (ofTrace l) &&
  vectors.all fun g =>
    let r := l ++ Slots.probe g
    let matchBits := (List.finRange 2).all fun i => f i == g i
    decide ((windowChecker 2).run l = (windowChecker 2).run (Slots.input g)) &&
      Staleness.isStale 2 r && Reference.search .si (ofTrace r) == matchBits &&
      Reference.search .ser (ofTrace r) == matchBits

#guard (Lag.checker 2 .si).run (Slots.input (fun _ : Fin 2 => false)) !=
  (Lag.checker 2 .si).run (Slots.input (fun i : Fin 2 => i == 0))

/-- All two by two bit matrices. -/
def matrices : List (Fin 2 → Fin 2 → Bool) :=
  vectors.flatMap fun a => vectors.map fun b k => if k = 0 then a else b

/-- One free data key per gap, starting with key 0. -/
def diagonalBits : Fin 2 → Fin 2 → Bool := fun k i => k == i

#guard Wide.free diagonalBits 0 0 && !Wide.free diagonalBits 0 1
#guard (Wide.batch [2,1] [1] 4 5).ops == [.read 2 4,.read 1 4,.write 1 5]
#guard (Wide.initial 2).txn.lastWrite 4 == some 0
#guard (Wide.row diagonalBits 1).txn.extReads == [(0,1),(2,1)]
#guard (Wide.put diagonalBits 1).txn.writeKeys == [1,3,4]
#guard matrices.length == 16 && matrices.all fun f =>
  let l := Wide.input f
  Staleness.isStale 1 l && decide (NamesBelow 1 5 3 l) && Reference.search .ser (ofTrace l) &&
  matrices.all fun g =>
    let r := l ++ Wide.probe g
    let ok := (List.finRange 2).all fun k => (List.finRange 2).all fun i => !g k i || f k i
    Staleness.isStale 2 r && Reference.search .si (ofTrace r) == ok &&
      Reference.search .ser (ofTrace r) == ok

/-- The two data keys take different positions in one round. -/
def chosen : Fin 2 → Fin 1 → Fin 2 := fun k _ => k

#guard Schedule.pick chosen 0 0 == 0 && Schedule.pick chosen 3 0 == 1
#guard Schedule.keys chosen 1 == [1,3]
#guard (Schedule.initial 2).txn.lastWrite 4 == some 0
#guard (Schedule.enter chosen 0).txn.extReads == [(0,0),(2,0)]
#guard (Schedule.leave chosen 1).txn.lastWrite 1 == some 2
#guard (Schedule.finish 2 1).txn.lastWrite 4 == some 3
#guard (Schedule.put chosen 1).txn.writeKeys == [1,3,4]
#guard (Schedule.rows chosen 2).length == 5
#guard Staleness.isStale 1 (Schedule.input chosen)
#guard separates .si 1 5 4 (Schedule.input chosen)
  (Schedule.input (m := 2) (n := 1) (fun _ _ => 0)) (Schedule.probe chosen)

/-- Select external reads in session 0 and in session 1 independently. -/
def tableChoices (a b : Bool) : Lag.Choices.Bits 1 1 1 1 := fun _ _ => (fun _ => a,fun _ => b)

#guard (Lag.Choices.flags (tableChoices true false) 0 0).1 1
#guard (Lag.Choices.initial 1 1).txn.lastWrite 1 == some 0
#guard (Lag.Choices.reader (tableChoices false true) 0 0 0).txn.extReads == [(1,0)]
#guard (Lag.Choices.writer (tableChoices true false) 0 0).txn.extReads == [(1,0),(0,0)]
#guard vectors.all fun f =>
  let l := Lag.Choices.input (tableChoices (f 0) (f 1))
  Staleness.isStale 1 l && decide (NamesBelow 2 2 2 l) && Reference.search .ser (ofTrace l) &&
  vectors.all fun g =>
    let r := Lag.Choices.input (tableChoices (g 0) (g 1))
    decide ((Lag.checker 2 .si).run l = (Lag.checker 2 .si).run r) ==
      (f 0 == g 0 && f 1 == g 1)

/-- One changing key. Its first overwrite reads the previous value when `b` is true. -/
def oneChoice (b : Bool) : Lag.Choices.Bits 0 0 1 3 :=
  fun _ i => (fun _ => b && i == 0,fun _ => false)

#guard
  let l := Lag.Choices.input (oneChoice true)
  let r := Lag.Choices.input (oneChoice false)
  [l,r].all (fun u => Staleness.isStale 1 u && decide (NamesBelow 1 1 4 u) &&
    Reference.search .ser (ofTrace u)) &&
  decide ((Lag.checker 2 .ser).run l ≠ (Lag.checker 2 .ser).run r)

def narrowFalse : Fin 1 → Bool := fun _ => false
def narrowTrue : Fin 1 → Bool := fun _ => true
def narrowTwoFalse : Fin 2 → Bool := fun _ => false
def narrowTwoTrue : Fin 2 → Bool := fun _ => true

#guard decide (Admissible.stale 1 (Narrow.input narrowTwoFalse))
#guard decide (Optimal.NamesBelow 2 3 3 (Narrow.input narrowTwoFalse))

example : Admissible.stale 2
    (Narrow.input narrowFalse ++ Narrow.probe narrowFalse) :=
  Narrow.stale_probe (by decide) narrowFalse narrowFalse

#guard decide (Admissible.stale 2
  (Narrow.input narrowFalse ++ Narrow.probe narrowFalse))
#guard decide (Reference.search .si
  (ofTrace (Narrow.input narrowFalse ++ Narrow.probe narrowFalse)))
#guard decide (Reference.search .ser
  (ofTrace (Narrow.input narrowFalse ++ Narrow.probe narrowFalse)))
#guard decide (Admissible.stale 2
  (Narrow.input narrowFalse ++ Narrow.probe narrowTrue))
#guard !decide (Reference.search .si
  (ofTrace (Narrow.input narrowFalse ++ Narrow.probe narrowTrue)))
#guard !decide (Reference.search .ser
  (ofTrace (Narrow.input narrowFalse ++ Narrow.probe narrowTrue)))
#guard decide (Reference.search .si
  (ofTrace (Narrow.input narrowTwoFalse ++ Narrow.probe narrowTwoFalse)))
#guard decide (Reference.search .ser
  (ofTrace (Narrow.input narrowTwoFalse ++ Narrow.probe narrowTwoFalse)))
#guard !decide (Reference.search .si
  (ofTrace (Narrow.input narrowTwoFalse ++ Narrow.probe narrowTwoTrue)))
#guard !decide (Reference.search .ser
  (ofTrace (Narrow.input narrowTwoFalse ++ Narrow.probe narrowTwoTrue)))
example : ofTrace (Narrow.input narrowFalse ++ Narrow.probe narrowFalse) ⊨ .si ↔
    narrowFalse = narrowFalse :=
  Narrow.probe_iff (by decide) (by decide) narrowFalse narrowFalse
example : ofTrace (Narrow.input narrowTwoFalse ++ Narrow.probe narrowTwoTrue) ⊨ .ser ↔
    narrowTwoFalse = narrowTwoTrue :=
  Narrow.probe_iff (by decide) (by decide) narrowTwoFalse narrowTwoTrue

def canonicalSample : Arrival ℕ ℕ := ⟨0, ⟨[.write 0 0]⟩⟩

def oneStateChecker : OnlineChecker ℕ ℕ where
  State := Unit
  init := ()
  step := fun _ _ => ()
  verdict := fun _ => true

example : oneStateChecker.Monitors .si (fun l : List (Arrival ℕ ℕ) => l = []) := by
  intro l hl
  subst l
  decide

example : oneStateChecker.run [] = oneStateChecker.run [canonicalSample] := rfl

example :
    ((Canonical.checker .si (fun l : List (Arrival ℕ ℕ) => l = [])).run []) ≠
      ((Canonical.checker .si (fun l : List (Arrival ℕ ℕ) => l = [])).run
        [canonicalSample]) := by
  intro h
  have hr := (Canonical.run_eq_iff .si
    (fun l : List (Arrival ℕ ℕ) => l = []) [] [canonicalSample]).mp h
  have hf := hr.1 []
  simp at hf

example :
    (Canonical.checker .si
      (Admissible.stale 3 : List (Arrival ℕ ℕ) → Prop)).Monitors .si
      (Admissible.stale 3) :=
  (Canonical.guarantees_withinFactor (I := .si) (d := 3) (by decide) (by decide)).1

example :
    (Canonical.checker .si (Admissible.stale 2)).WithinFactor .si
      (Admissible.stale 2)
      (fun p : {p : ℕ × ℕ × ℕ // 2 ≤ p.1 ∧ 3 ≤ p.2.1 ∧ 2 ≤ p.2.2} =>
        CC.Window.All.Within 2 p.val.2.1 p.val.2.2 p.val.1) 362 0 :=
  Canonical.withinFactor_narrow (I := .si) (d := 2) (by decide) (by decide)

example :
    let D := 3 * 2
    let B := 2 * D + D * D
    (Lag.checker 2 .si).Monitors .si (Admissible.stale 2) ∧
    (Lag.checker 2 .si).TightBits .si (Admissible.stale 2)
      (fun (V : {v : ℕ // 2 ≤ v}) l =>
        Admissible.stale 2 l ∧ NamesBelow 2 3 V.val l)
      (fun V => V.val - 1) (3 * (2 + B + 2 + D + 3 + 1)) (Lag.bits 2 3 1 2) := by
  simpa using (Lag.monitors_tightBits_narrow (I := .si) (d := 2) (K := 3) (S := 2)
    (by decide) (by decide) (by decide) (by decide))

end IsolationMonitoring.Optimal.Blind
