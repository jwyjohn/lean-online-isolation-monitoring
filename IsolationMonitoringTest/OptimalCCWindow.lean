module

public import IsolationMonitoring
public import IsolationMonitoringTest.Staleness
meta import IsolationMonitoring
meta import IsolationMonitoringTest.Staleness

/-!
# Executable checks of the CC window checker

`agrees` compares each prefix with reference saturation. The examples include a cycle
through a version outside the window, a path across keys, and a cycle from two reads.
`small` enumerates short inputs with a single operation per arrival. `smallState` checks
state equality and the sizes of both finite sets after 300 reads.
`subsetProbes` checks all eight fields when each reader also writes another key pair.
`oneMark` identifies the extra mark after a read of the oldest version.
`checkProject` compares the two runs at each prefix and checks idempotence.
`coveredTag` tests a difference that remains after projection at window size two.
`checkShield` checks the restriction, its idempotence and the reference verdict.
`mutualSupply` checks two older versions that supply each other without adding a path.
`coveredOwn` tests a tag of the source key after the first version expires.
`splitAfterRead` checks both orders of composition of the restrictions.
`checkCompact` reconstructs the marks when each key has at most two versions.
`checkTag` tests a link after its target and signal have left the window.
`checkNarrow` restricts each state of a larger window.
`checkLimited` tests the ten links of five active sources with six source versions.
`checkRounds` reads the same value after two different rounds of blind writes.
`checkQuery` compares the query checker with reference saturation.
`Kernel` checks the request order, both results of `Query.EqualTests`, state equality
and rejection after a read.
`twoRequests` tests a difference that needs two requests.
In `crossed` a third key prevents isolation. The window states differ by one tag.
The query states agree.
`limits` compares both label costs with the joint lower bound outside `All.Covered`.
`earlier` tests a separating read when the sets of earlier versions differ.
`omissions` compares both checkers that omit initial data with saturation.
-/

namespace IsolationMonitoring.Optimal.CC.Window

open History ManyKeys

example : (queryChecker 2).WithinFactor .cc (Admissible.stale 2)
    (fun p : ℕ × ℕ × ℕ => All.Within 2 p.1 p.2.1 p.2.2) 135 1 :=
  (query_guarantees_withinFactor 2).2.2

example : (IsolationMonitoring.SI.Front.allDepthChecker 2).WithinFactor .si
    (Admissible.updateStale 2)
    (fun p : IsolationMonitoring.SI.Front.RangeLimits =>
      SI.Within 2 p.val.2.1 p.val.2.2 p.val.1) 2160 0 :=
  IsolationMonitoring.SI.Front.withinFactor_all 2

example : (IsolationMonitoring.Optimal.SER.Window.allDepthChecker 2).WithinFactor .ser
    (Admissible.updateStale 2)
    (fun p : IsolationMonitoring.SI.Front.RangeLimits =>
      SI.Within 2 p.val.2.1 p.val.2.2 p.val.1) 2160 0 :=
  IsolationMonitoring.Optimal.SER.Window.withinFactor_all 2

example : (windowChecker 2).WithinFactor .cc (Admissible.stale 2)
    (fun p : All.Limits 2 => All.Within 2 p.val.2.1 p.val.2.2 p.val.1) 450000 0 :=
  All.withinFactor_all 2 (by decide)

example : (windowChecker 2).WithinFactor .cc (Admissible.stale 2)
    (fun p : All.ExtendedLimits 2 => All.Within 2 p.val.2.1 p.val.2.2 p.val.1) 450000 0 :=
  All.withinFactor_extended 2 (by decide)

/-- Each prefix is admissible and gives the same verdict as reference saturation. -/
def agrees (d : ℕ) (l : List (Arrival ℕ ℕ)) : Bool :=
  l.inits.all fun p => Staleness.isStale d p &&
    ((windowChecker d).verdictAfter p == Reference.saturation .cc (ofTrace p))

#guard agrees 2 causal
#guard Reference.saturation .ra (ofTrace causal)
#guard !Reference.saturation .cc (ofTrace causal)
#guard !(windowChecker 2).verdictAfter causal

/-- The writer of value 1 reaches the writer of value 0. Value 0 then leaves the window. -/
def expired : List (Arrival ℕ ℕ) :=
  [writeAt 0 (0, 0), writeAt 1 (0, 1), Probes.read 1 (0, 0), writeAt 2 (0, 2)]

/-- The old value has left the window. The code retains a mark for the path to that value
in the frontier of session 0. -/
def expiredCode : Bool :=
  match (windowChecker 2).run expired with
  | none => false
  | some σ =>
    let (v, b) := encode 2 1 3 3 σ
    σ.cells.card == 2 && v (0, 0) == some 2 && v (0, 1) == some 1 &&
      b (.inl 0, (0, 1), none) && !b (.inl 2, (0, 1), none)

#guard expiredCode
#guard (windowChecker 2).verdictAfter expired
#guard agrees 2 (expired ++ [Probes.read 0 (0, 1)])
#guard !(windowChecker 2).verdictAfter (expired ++ [Probes.read 0 (0, 1)])
#guard (windowChecker 2).verdictAfter (expired ++ [Probes.read 2 (0, 1)])

/-- A write of key 0 reaches a version of key 1 that leaves the window. The next read
of key 1 adds a path through that version. The final read closes a cycle. -/
def across : List (Arrival ℕ ℕ) :=
  [writeAt 0 (0, 0), readWriteAt 0 (0, 0) (1, 0), writeAt 1 (1, 1), writeAt 2 (1, 2),
    Probes.read 0 (1, 1), readWriteAt 1 (1, 1) (0, 1), Probes.read 1 (0, 0)]

#guard agrees 2 across
#guard (windowChecker 2).verdictAfter across.dropLast
#guard !(windowChecker 2).verdictAfter across

/-- Two writers write both keys. The two reads require opposite writer orders. -/
def opposite : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 3, .write 0 0, .write 1 0]⟩⟩, ⟨1, ⟨[.write 0 1, .write 1 1]⟩⟩,
    ⟨2, ⟨[.read 0 1, .read 1 0]⟩⟩]

#guard agrees 2 opposite
#guard !(windowChecker 2).verdictAfter opposite
#guard agrees 0 opposite.dropLast
#guard (windowChecker 0).run opposite.dropLast = (windowChecker 0).init
#guard (windowChecker 1).run (expired.take 2) = (windowChecker 1).init

/-- Repeated blind writes, reads and writes of a second key. -/
def moving : List (Arrival ℕ ℕ) :=
  (List.range 6).flatMap fun i =>
    [writeAt (i % 2) (0, i), readWriteAt 2 (0, i) (1, i), Probes.read (i % 2) (1, i)]

#guard [1, 2, 3].all fun d => agrees d moving && (windowChecker d).verdictAfter moving
#guard agrees 3 (moving ++ [Probes.read 2 (0, 3)])
#guard !(windowChecker 3).verdictAfter (moving ++ [Probes.read 2 (0, 3)])

/-- All admissible inputs of length at most `n` over the arrivals in `al`. -/
def small (d : ℕ) (al : List (Arrival ℕ ℕ)) : ℕ → List (List (Arrival ℕ ℕ))
  | 0 => [[]]
  | n + 1 => [] :: (small d al n).flatMap fun l =>
    (al.map fun a => l ++ [a]).filter (Staleness.isStale d)

/-- Compare all prefixes in the enumeration with reference saturation. -/
def compareSmall (K V S d : ℕ) : Bool :=
  let al := (List.range S).flatMap fun s => (List.range K).flatMap fun k =>
    (List.range V).flatMap fun v => [writeAt s (k, v), Probes.read s (k, v)]
  let ls := small d al 3
  ls.any (fun l => l.length == 3) &&
    ls.all fun l => (windowChecker d).verdictAfter l == Reference.saturation .cc (ofTrace l)

#guard [1, 2, 3].all (compareSmall 1 3 3)
#guard [1, 2, 3].all (compareSmall 2 2 2)

/-- Three writes and `n` reads of the newest version. -/
def repeated (n : ℕ) : List (Arrival ℕ ℕ) :=
  [writeAt 0 (0, 0), writeAt 1 (0, 1), writeAt 0 (0, 2)] ++
    List.replicate n (Probes.read 2 (0, 2))

/-- The reads after the first leave the state unchanged. The window has two cells and
the table has five marks. -/
def smallState : Bool :=
  let o := (windowChecker 2).run (repeated 300)
  decide (o = (windowChecker 2).run (repeated 1)) &&
    match o with
    | none => false
    | some σ => σ.cells.card == 2 && σ.paths.card == 5

#guard (repeated 300).length = 303
#guard NamesBelow 3 1 3 (repeated 300)
#guard Staleness.isStale 2 (repeated 300)
#guard smallState

/-- Each session reads one of the two values on the other pair of keys. -/
def selected (r : Subsets.Field 2 2 4) : Bool := r.1.2.val == r.2.val

/-- Compare the two verdicts and the selected bit after each probe. -/
def subsetProbes : Bool :=
  let l := Subsets.input selected
  let rs := Subsets.fields (fun _ : Subsets.Field 2 2 4 => true)
  rs.length == 8 && decide (NamesBelow 4 4 2 l) && rs.all fun r =>
    let i := (r.1.1, if r.1.2.val = 0 then (1 : Fin 2) else 0)
    let w := Subsets.probe 4 (Subsets.reader r) i r.1
    Staleness.isStale 2 (l ++ w) &&
      ((windowChecker 2).verdictAfter (l ++ w) != selected r) &&
      (Reference.saturation .cc (ofTrace (l ++ w)) != selected r)

#guard subsetProbes

/-- Session 1 reads the older of the two versions that session 0 wrote. -/
def oldRead := Forget.twoWrites 0 1 ++ [Probes.read 1 (0, 0)]

#guard agrees 2 oldRead
#guard (windowChecker 2).run (Forget.twoWrites 0 1) ≠ (windowChecker 2).run oldRead

/-- The two states have the same cells. The read adds just one path mark. -/
def oneMark : Bool :=
  match (windowChecker 2).run (Forget.twoWrites 0 1), (windowChecker 2).run oldRead with
  | some σ, some τ =>
    let p : Index × Mark := (.inl 1, (0, 0), some 0)
    decide (σ.cells = τ.cells ∧ p ∉ σ.paths ∧ τ.paths = insert p σ.paths)
  | _, _ => false

#guard oneMark
#guard (projectChecker 2).run (Forget.twoWrites 0 1) = (projectChecker 2).run oldRead

/-- The projected checker gives the projection of each original state.
Projecting this state again has no effect. -/
def checkProject (d : ℕ) (l : List (Arrival ℕ ℕ)) : Bool :=
  l.inits.all fun p =>
    let o : Option State := (windowChecker d).run p
    let q : Option State := (projectChecker d).run p
    Staleness.isStale d p && decide (q = o.map (project d) ∧ q.map (project d) = q)

#guard checkProject 0 opposite.dropLast
#guard [1, 2, 3].all fun d => checkProject d moving
#guard [across, causal, oldRead, opposite, Cover.first, Cover.second].all (checkProject 2)
#guard (projectChecker 2).run (repeated 300) = (projectChecker 2).run (repeated 1)
#guard agrees 2 Cover.first
#guard agrees 2 Cover.second

/-- In the row of session 2 both states have the tag for the newer source.
The read adds the tag for the older source. A write of key 0 removes the difference. -/
def coveredTag : Bool := Id.run do
  let some σ := ((projectChecker 2).run Cover.first : Option State) | return false
  let some τ := ((projectChecker 2).run Cover.second : Option State) | return false
  let p : Index × Mark := (.inl 2, (0, 0), some 1)
  let q : Index × Mark := (.inl 2, (0, 1), some 1)
  let w := [writeAt 3 (0, 2)]
  let l := Cover.first ++ w
  let r := Cover.second ++ w
  return decide (σ.cells = τ.cells ∧ p ∉ σ.paths ∧ q ∈ σ.paths ∧ τ.paths = insert p σ.paths) &&
    agrees 2 l && agrees 2 r && (projectChecker 2).verdictAfter l &&
    decide ((projectChecker 2).run l = (projectChecker 2).run r)

#guard coveredTag

/-- At every prefix, check staleness, reference saturation, the restriction of
the full state and idempotence of this restriction. -/
def checkShield (d : ℕ) (l : List (Arrival ℕ ℕ)) : Bool :=
  l.inits.all fun p =>
    let o : Option State := (windowChecker d).run p
    let q : Option State := (shieldChecker d).run p
    Staleness.isStale d p && (shieldChecker d).verdictAfter p ==
      Reference.saturation .cc (ofTrace p) && decide (q = o.map (shield d) ∧ q.map (shield d) = q)

#guard checkShield 0 opposite.dropLast
#guard [1, 2, 3].all fun d => checkShield d moving
#guard [across, causal, oldRead, opposite, expired, Cover.first, Cover.second].all (checkShield 2)
#guard (shieldChecker 2).run (Forget.twoWrites 0 1) = (shieldChecker 2).run oldRead
#guard (shieldChecker 2).run Cover.first = (shieldChecker 2).run Cover.second
#guard (shieldChecker 2).run (repeated 300) = (shieldChecker 2).run (repeated 1)
#guard [Shield.chain, Shield.chainRead].all (checkShield 2)
#guard (projectChecker 2).run Shield.chain = (projectChecker 2).run Shield.chainRead
#guard (shieldChecker 2).run Shield.chain ≠ (shieldChecker 2).run Shield.chainRead

/-- In the first input the older versions have the same writer. They supply each
other, and no live source adds a path to either version. Check the two sets of origins
and the tag that distinguishes the shield states after the two inputs. -/
def mutualSupply (l r : List (Arrival ℕ ℕ)) : Bool := Id.run do
  let some σ := ((windowChecker 2).run l : Option State) | return false
  let some τ := ((windowChecker 2).run r : Option State) | return false
  let some p := ((shieldChecker 2).run l : Option State) | return false
  let some q := ((shieldChecker 2).run r : Option State) | return false
  let tag : Index × Mark := (.inr (1, 0), (0, 0), some 1)
  return decide (Shield.Supplies σ.paths (0, 0) (1, 0) ∧ Shield.Supplies σ.paths (1, 0) (0, 0) ∧
    (∀ a ∈ σ.cells.image Prod.fst, ¬ Projection.CanAdd σ.paths a (0, 0) ∧
      ¬ Projection.CanAdd σ.paths a (1, 0)) ∧
    Shield.origins 2 σ.cells σ.paths = σ.cells.image Prod.fst ∧
    Shield.origins 2 τ.cells τ.paths = {(0, 1), (1, 1)} ∧ tag ∈ p.paths ∧ tag ∉ q.paths)

#guard [Shield.together, Shield.apart].all (checkShield 2)
#guard mutualSupply Shield.together Shield.apart
#guard (projectChecker 2).run Shield.together = (projectChecker 2).run Shield.apart
#guard (shieldChecker 2).run Shield.together ≠ (shieldChecker 2).run Shield.apart

/-- Both younger versions reach value 0. Session 0 can read value 1 after
value 0 expires. The younger versions already have conflicts in this session. -/
def coveredOwn : Bool := Id.run do
  let l := [writeAt 0 (0, 0), writeAt 1 (0, 1), Probes.read 4 (0, 0),
    Probes.read 4 (0, 1), writeAt 2 (0, 2), Probes.read 2 (0, 0),
    writeAt 3 (0, 3), Probes.read 3 (0, 2)]
  let r := l ++ [Probes.read 0 (0, 1)]
  let some σ := ((windowChecker 3).run l : Option State) | return false
  let some τ := ((windowChecker 3).run r : Option State) | return false
  let m : Index × Mark := (.inl 0, (0, 1), some 0)
  let conflict (v : ℕ) : Index × Mark := (.inl 0, (0, v), none)
  return checkShield 3 r && decide (m ∉ σ.paths ∧ m ∈ τ.paths) &&
    decide (conflict 2 ∈ σ.paths ∧ conflict 3 ∈ σ.paths) &&
    decide ((0, 1) ∈ Shield.origins 3 τ.cells τ.paths) &&
    decide ((shieldChecker 3).run l = (shieldChecker 3).run r)

#guard coveredOwn

/-- The composed states agree before a common read and differ after it.
Check the two admissible traces against reference saturation. -/
def splitAfterRead (f : State → State) (l r : List (Arrival ℕ ℕ)) (x : Version) : Bool :=
  let p := l ++ [Probes.read 2 x]
  let q := r ++ [Probes.read 2 x]
  checkShield 2 p && checkShield 2 q && restrictedRun 2 f l == restrictedRun 2 f r &&
    restrictedRun 2 f p != restrictedRun 2 f q

#guard splitAfterRead (shield 2 ∘ project 2) Cover.first Cover.second (1, 2)
#guard splitAfterRead (project 2 ∘ shield 2) Shield.links Shield.linksRead (2, 0)

/-- Check every source, row and tag on two keys, four sessions and two values. -/
def checkCompact (l : List (Arrival ℕ ℕ)) : Bool := Id.run do
  let some σ := ((windowChecker 2).run l : Option State) | return false
  let o : Option State := retainingChecker.run l
  unless decide (o = some σ) do return false
  let (v, f, o) := compactEncode 2 2 2 4 σ
  let slots := (List.finRange 2) ×ˢ (List.finRange 2)
  let rows := (List.finRange 4).map Sum.inl ++ slots.map Sum.inr
  for p in slots do
    unless v p == value 2 σ p do return false
    let some a := version 2 σ p | continue
    for r in rows do
      let some i := index 2 σ r | continue
      for t in [none, some 0, some 1] do
        let mark := slots.any fun q =>
          f (r, q) && o (q, p) && match version 2 σ q with
            | none => false
            | some y => t == some y.1 || (t.isNone && y.1 == a.1 && y != a)
        unless mark == decide ((i, a, t) ∈ σ.paths) do return false
  return true

#guard checkCompact oldRead
#guard checkCompact (Subsets.input (fun _ : Subsets.Field 1 2 4 => true))
#guard checkCompact (Subsets.input (fun r : Subsets.Field 1 2 4 => r.2 == r.1.2))

/-- Select or skip the first signal. Check the stored tag and the probe verdict
after three more writes to each of the target and signal keys. -/
def checkTag (hit : Bool) : Bool := Id.run do
  let t : Tags.Link 2 2 := ((0, 0), 0)
  let R := fun p : Tags.Link 2 2 × Fin 1 => hit && p.1 == t
  let l := Tags.input R
  let q := l ++ Tags.probe t (0 : Fin 1)
  let some σ := ((windowChecker 3).run l : Option State) | return false
  let tag : Index × Mark := (.inl 12, Tags.source t.1, some (Tags.target t).1)
  let live := σ.cells.image Prod.fst
  return decide (NamesBelow 13 6 4 l) && Staleness.isStale 3 q &&
    decide (Tags.target t ∉ live ∧ Tags.signal t ∉ live) &&
    decide (tag ∈ σ.paths) == hit && (windowChecker 3).verdictAfter q != hit &&
    Reference.saturation .cc (ofTrace q) != hit

#guard checkTag false
#guard checkTag true

/-- Restrict the depth six state at each prefix, including rejected prefixes. -/
def checkNarrow (d : ℕ) (l : List (Arrival ℕ ℕ)) : Bool :=
  l.inits.all fun p =>
    let o : Option State := (windowChecker 6).run p
    let q : Option State := (windowChecker d).run p
    Staleness.isStale d p && decide (q = o.map (narrow d))

#guard checkNarrow 0 opposite.dropLast
#guard [1, 2, 3].all fun d => checkNarrow d moving
#guard [across, opposite, expired].all (checkNarrow 2)

/-- Choose one target per active source. Check each read probe at depth four
with values below five on the prefix. The sixth source sends no signal. -/
def checkLimited : Bool := Id.run do
  let R : Tags.Choices 5 2 1 := fun p => p.1.1.val % 2 == p.1.2.val
  let l := Tags.limited 3 R
  unless decide (NamesBelow 17 6 5 l) && checkNarrow 4 l do return false
  for i in List.finRange 5 do
    for j in List.finRange 2 do
      let t := Tags.linkAt (w := 3) (by decide) i j
      let q := l ++ Tags.probeFrom 5 t (0 : Fin 1)
      let hit := R ((i, j), 0)
      unless Staleness.isStale 4 q && (windowChecker 4).verdictAfter q != hit &&
          Reference.saturation .cc (ofTrace q) != hit do return false
  return true

#guard checkLimited
#guard active 4 6 5 = 5
#guard valueWriters 4 6 5 = 16
#guard valueBits 4 6 5 32 = 160
#guard valueBits 3 9 27 48 = tagBits 3 9 48
#guard valueBits 3 9 (2 ^ 2048) 48 = 554

/-- One value occurs in opposite rounds. The read in its writer session
succeeds only when that value occurs in the second round. -/
def checkRounds : Bool := Id.run do
  let x : ValueCount.Place 2 2 → Fin 2 := fun _ => 0
  let z : ValueCount.Place 2 2 → Fin 2 := fun _ => 1
  let l := ValueCount.both x (fun i => some (z i))
  let r := ValueCount.both z (fun _ => none)
  unless decide (NamesBelow 4 2 6 l ∧ NamesBelow 4 2 6 r) do return false
  for i in Subsets.items 2 2 do
    let q := [Probes.read (ValueCount.session i) (ValueCount.name i (some (z i)))]
    unless agrees 4 (l ++ q) && agrees 4 (r ++ q) &&
        (windowChecker 4).verdictAfter (l ++ q) &&
        !(windowChecker 4).verdictAfter (r ++ q) do return false
  return true

#guard checkRounds

/-- Check admissibility and compare the query verdict with reference saturation. -/
def checkQuery (d : ℕ) (l : List (Arrival ℕ ℕ)) : Bool :=
  Staleness.isStale d l &&
    ((queryChecker d).verdictAfter l == Reference.saturation .cc (ofTrace l))

#guard checkQuery 0 opposite.dropLast
#guard [1, 2, 3].all fun d => checkQuery d moving
#guard checkQuery 3 (moving ++ [Probes.read 2 (0, 3)])
#guard [causal, expired, across, opposite, oldRead].all (checkQuery 2)
#guard (queryChecker 2).run (repeated 300) = (queryChecker 2).run (repeated 1)
#guard (queryChecker 2).run (Forget.twoWrites 0 1) = (queryChecker 2).run oldRead
#guard (queryChecker 2).run Shield.chain = (queryChecker 2).run Shield.chainRead
#guard [Shield.together, Shield.apart].all (checkQuery 2)
#guard (queryChecker 2).run Shield.together = (queryChecker 2).run Shield.apart
#guard [Cover.first, Cover.second].all (checkQuery 2)
#guard (queryChecker 2).run Cover.first = (queryChecker 2).run Cover.second

namespace Kernel

/-- The state after two writes of one key in session 0. -/
def base : State :=
  ((windowChecker 2).run (Forget.twoWrites 0 1) : Option State).get (by decide +kernel)

/-- After the two writes, session 1 reads the older version. -/
def readOld : State :=
  ((windowChecker 2).run oldRead : Option State).get (by decide +kernel)

/-- Each version has its own writer session. -/
def separate : State :=
  ((windowChecker 2).run [writeAt 0 (0, 0), writeAt 1 (0, 1)] : Option State).get
    (by decide +kernel)

example : (Query.ordered 2 base.cells {.inl 0, .inl 1}).length = 2 := by decide +kernel
example : Query.EqualTests 2 base.cells base.paths readOld.paths := by decide +kernel
example : ¬ Query.EqualTests 2 base.cells base.paths separate.paths := by decide +kernel

#guard Query.EqualTests 2 base.cells base.paths readOld.paths
#guard ¬ Query.EqualTests 2 base.cells base.paths separate.paths

/-- Two sessions write distinct keys. -/
def independent := [writeAt 0 (0, 0), writeAt 1 (1, 0)]

example : (windowChecker 2).run independent = (windowChecker 2).run independent.reverse := by
  decide +kernel

example : (queryChecker 2).run independent = (queryChecker 2).run independent.reverse := by
  decide +kernel

example :
    Query.Tree.test (.inl 0, (0, 0))
        (.result (some {(.inl 0, (0, 0), some 0), (.inl 0, (0, 1), some 0)})) (.result none) =
    Query.Tree.test (.inl 0, (0, 0))
        (.result (some {(.inl 0, (0, 1), some 0), (.inl 0, (0, 0), some 0)})) (.result none) := by
  decide +kernel

example : (queryChecker 2).verdictAfter (Forget.twoWrites 0 1 ++ [Probes.read 0 (0, 0)]) =
    false := by decide +kernel

example : (Subsets.fields (fun _ : Subsets.Field 1 2 3 => true)).length = 2 := by
  decide +kernel

end Kernel

/-- The two responses agree for the empty list and each single hidden request.
Two requests make the extra read visible. A continuation confirms the difference. -/
def twoRequests : Bool := Id.run do
  let l := [writeAt 0 (0, 0), writeAt 0 (1, 0), writeAt 1 (0, 1), writeAt 2 (1, 1),
    writeAt 2 (1, 2)]
  let r := l ++ [Probes.read 3 (1, 1)]
  let some p := ((queryChecker 2).run l : Option Query.Ledger) | return false
  let some q := ((queryChecker 2).run r : Option Query.Ledger) | return false
  let u := Query.ordered 2 p.cells (p.tree.rows ∪ q.tree.rows)
  let es : List Query.Request := [(.inr (0, 1), (0, 0)), (.inl 0, (1, 1))]
  let w := [Probes.read 4 (0, 1), Probes.read 4 (0, 0), Probes.read 0 (1, 1),
    writeAt 6 (1, 3), Probes.read 3 (1, 3), readWriteAt 7 (1, 3) (0, 2), Probes.read 7 (0, 1)]
  return p.cells == q.cells && p.tree.get [] == q.tree.get [] &&
    u.all (fun e => p.tree.get [e] == q.tree.get [e]) &&
    p.tree.get es != q.tree.get es && checkQuery 2 (l ++ w) && checkQuery 2 (r ++ w) &&
    (queryChecker 2).verdictAfter (l ++ w) != (queryChecker 2).verdictAfter (r ++ w)

#guard twoRequests

/-- A writer starts on key 2. Session 2 reads one version of each of keys
0 and 1. Session `s` then replaces both versions of key 1. -/
def crossed (s v : ℕ) :=
  [writeAt 1 (2, 0), writeAt 0 (0, 0), writeAt 1 (0, 1), writeAt 0 (1, 0),
    writeAt 1 (1, 1), Probes.read 1 (1, 0), Probes.read 2 (0, v), Probes.read 2 (1, 1 - v),
    writeAt s (1, 2), writeAt s (1, 3)]

#guard [0, 1, 3].all fun s =>
  let l := crossed s 0
  let r := crossed s 1
  checkQuery 2 l && checkQuery 2 r && Reference.saturation .cc (ofTrace l) &&
    decide ((windowChecker 2).run l ≠ (windowChecker 2).run r) &&
    decide ((queryChecker 2).run l = (queryChecker 2).run r)

/-- Check the two label costs and the joint lower bound outside the six ranges. -/
def limits (d K V S F W L : ℕ) : Bool :=
  !decide (All.Covered (min d V) K V S) && All.lowerBits d K V S == L &&
    Query.futuresBits d K V == F && Query.windowBits d K V == W

#guard limits 2 51 307 51 16575 918 2450
#guard limits 2 33 199 34 7095 528 1024
#guard limits 2 33 65 67 2607 462 2080
#guard limits 33 1 33 7 231 198 122
#guard limits 2 51 1000000 51 51002040 2040 2450

/-- A read separates two prefixes with the same ordered window. Only the longer
prefix has used value 2. A write of that value is admissible only after the other prefix. -/
def earlier : Bool :=
  let l := [writeAt 0 (0, 2)] ++ Forget.twoWrites 0 1
  let r := [writeAt 0 (0, 0), writeAt 1 (0, 1)]
  let w := [Probes.read 0 (0, 0)]
  let z := [writeAt 2 (0, 2)]
  (Staleness.versions l 0).take 2 == (Staleness.versions r 0).take 2 &&
    !Staleness.isStale 2 (l ++ z) && Staleness.isStale 2 (r ++ z) &&
    decide ((queryChecker 2).run l ≠ (queryChecker 2).run r) &&
    checkQuery 2 (l ++ w) && checkQuery 2 (r ++ w) &&
    !(queryChecker 2).verdictAfter (l ++ w) && (queryChecker 2).verdictAfter (r ++ w)

#guard earlier

/-- Both checkers that skip initial data agree with saturation on each prefix. -/
def omissions (l : List (Arrival ℕ ℕ)) : Bool :=
  l.inits.all fun w =>
    let ok := Reference.saturation .cc (ofTrace w)
    Staleness.isStale 2 w && omitChecker.verdictAfter w == ok &&
      (nameChecker 0 0).verdictAfter w == ok

#guard [causal, expired, across, opposite, oldRead,
  [writeAt 1 (1, 0), writeAt 0 (0, 0), Probes.read 1 (0, 0)],
  [writeAt 0 (0, 7), writeAt 0 (0, 8), Probes.read 0 (0, 7)]].all omissions
#guard (small 2 [writeAt 0 (0, 0), writeAt 0 (0, 1), writeAt 1 (0, 0),
  Probes.read 0 (0, 0), Probes.read 1 (0, 1)] 4).all omissions

example : omitChecker.run [] = omitChecker.run (Omit.seed ++ [Probes.read 0 (0, 0)]) := by
  decide +kernel

example : (nameChecker 0 0).run Omit.seed = (nameChecker 0 0).run [writeAt 0 (0, 7)] := by
  decide +kernel

example : (queryChecker 2).run Omit.seed ≠ (queryChecker 2).run [writeAt 0 (0, 7)] := by
  decide +kernel

end IsolationMonitoring.Optimal.CC.Window
