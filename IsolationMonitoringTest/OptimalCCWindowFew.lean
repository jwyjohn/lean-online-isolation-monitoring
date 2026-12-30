module

public import IsolationMonitoring
public import IsolationMonitoringTest.Staleness
meta import IsolationMonitoring
meta import IsolationMonitoringTest.Staleness

/-!
# CC window checks with few sessions

Check the name limits and the verdicts of reference saturation and the window checker.
For each family, test the same probe on two different inputs.
Check the formulas for the chain code, the shared tables and the lower bounds.
Test the choices of signal prefixes, the effective depth and the sum of costs.
Check the order on one key after two rounds, the cost of edge lengths and
the use of part of the available tags.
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

/-- Session 0 writes row `(x,x)` and then row `(y,2)` on keys 0 and 1. -/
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

open ManyKeys

/-- Two writers and two readers use two signals per writer. Reader 2
selects `c` signals of writer 0. All other pairs select both signals. -/
def segments (c : Fin 3) : Cuts.Choice 2 2 2 :=
  fun p => if p = (0,0) then c else 2

#guard Cuts.startAt (0,0) (1 : Fin 2) == (1,0)
#guard Cuts.point (0,0) ((0,1) : Fin 2 × Fin 2) == (5,1)
#guard Cuts.point (0,0) ((1,0) : Fin 2 × Fin 2) == (5,0)
#guard Cuts.bell (0,0) ((0,1) : Fin 2 × Fin 2) == (2,1)
#guard Cuts.audience (segments 1) (0,1) == [3]
#guard Cuts.send 0 (2,1) [3] == [writeAt 0 (2,1),Probes.read 3 (2,1)]
#guard Cuts.step (0,0) (segments 1) (0,1) ==
  [writeAt 0 (5,1),writeAt 0 (2,1),Probes.read 3 (2,1)]
#guard (Cuts.stages 2 2).map (fun p => p.2.val) == [0,0,1,1]
example : Cuts.stages 2 2 = [(0,0),(1,0),(0,1),(1,1)] := by decide +kernel
#guard separates 2 8 2 4 (Cuts.input (segments 1)) (Cuts.input (segments 2))
  (Cuts.probe (0 : Fin 2) (1 : Fin 2) (0 : Fin 2))
#guard separates 2 8 2 4 (Cuts.input (segments 0)) (Cuts.input (segments 1))
  (Cuts.probe (0 : Fin 2) (0 : Fin 2) (0 : Fin 2))

/-- Only the first round of the first block has a variable choice. -/
def saved (c : Fin 2) : Cuts.Tables 2 2 1 1 :=
  fun i _ => if i = (0,0) then c else 1

#guard Cuts.offset 1 ((1,1) : Cuts.Round 2 2) == (5,1)
#guard Cuts.save ((1,1) : Cuts.Round 2 2) (0 : Fin 1) == (9,1)
#guard (Cuts.period (5,1) (saved 0 (1,1))).length == 4
#guard (Cuts.runRound ((1,1) : Cuts.Round 2 2) (saved 0 (1,1))).length == 5
#guard (Cuts.rounds (saved 0) [(0,0),(1,1)]).length == 9
#guard separates 3 10 2 2 (Cuts.history (saved 0)) (Cuts.history (saved 1))
  (Cuts.roundProbe ((0,0) : Cuts.Round 2 2) (0 : Fin 1) 0 (0 : Fin 1))
#guard separates 3 10 4 4
  (Cuts.history (B := 1) (w := 2) fun _ => segments 1)
  (Cuts.history (B := 1) (w := 2) fun _ => segments 2)
  (Cuts.roundProbe ((0,0) : Cuts.Round 1 2) (0 : Fin 2) 0 (1 : Fin 2))

/-- In each of two rounds, both writers share a source key. -/
def slots : Bands.Placement 2 2 1 4 :=
  ⟨fun p => (0,finProdFinEquiv p),fun _ _ e => finProdFinEquiv.injective (Prod.mk.inj e).2⟩

/-- Reader 2 can skip the first signal of writer 0. -/
def selection (hit : Bool) : Bands.Matrix 2 2 :=
  fun p => hit || p != (0,0,0)

#guard Bands.src slots 0 0 == (0,0)
#guard Bands.sig slots 0 1 == (1,1)
#guard Bands.row slots 1 1 == (1,7)
#guard Bands.readers (selection false) 0 0 == [3]
#guard (Bands.period slots (selection true) 1).length == 10
#guard separates 9 2 8 4 (Bands.input slots (selection false)) (Bands.input slots (selection true))
  (Bands.probe slots 0 0 0)

#guard Layers.src (1 : Fin 2) (0 : Fin 2) == (0,2)
#guard Layers.dst (1 : Fin 2) (0 : Fin 2) == (0,6)
#guard Layers.link (1 : Fin 2) 0 == 6
#guard Layers.sources (0 : Fin 2) == [4,5]
#guard Layers.targets (selection false) 0 0 == [6]
#guard (Layers.period (selection true) 0).length == 12
#guard separates 8 1 8 8 (Layers.input (selection false)) (Layers.input (selection true))
  (Layers.probe (0 : Fin 2) (0 : Fin 2) 0)

/-- Each writer has a separate source key and two rounds. -/
def placement : Targets.Layout 2 1 2 2 :=
  ⟨fun p => (p.2,p.1),fun _ _ e => Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1⟩

/-- In round zero, writer 0 selects `c` readers for target 0. -/
def groups (c : Fin 3) : Targets.Choices 2 1 2 :=
  fun i p => if i = 0 ∧ p = (0,0,0) then c else 2

#guard Targets.dst (1 : Fin 2) ((0,0,1) : Targets.Item 1 2) == (5,2)
#guard Targets.bell (1 : Fin 2) ((0,0,1) : Targets.Item 1 2) == (2,3)
#guard Targets.saved placement 1 0 == (6,1)
#guard Targets.audience (groups 1 0) (0,0,0) == [2]
#guard (Targets.step (0 : Fin 2) (groups 1 0) (0,0,0)).length == 3
#guard (Targets.order (groups 1 0)).getLast? == some (0,0,0)
example : Targets.order (groups 1 0) = [(0,0,1),(1,0,0),(1,0,1),(0,0,0)] := by
  decide +kernel
#guard (Targets.period placement (groups 1) 0).length == 19
#guard separates 3 8 4 4 (Targets.input placement (groups 1)) (Targets.input placement (groups 2))
  (Targets.probe placement 0 (0,0,0) 1)

private def groupChoices (hit : Bool) : Cuts.Choice 2 1 2 :=
  fun p => if p = (0,0) then if hit then 1 else 0 else 2

private def groupInput (hit : Bool) :=
  Groups.input (c := 1) (b := 2) (n := 1) (q := 2) (groupChoices hit)

private def groupProbe :=
  Groups.probe (c := 1) (b := 2) (n := 1) (q := 2)
    ((0,0) : Fin 2 × Fin 2) (0 : Fin 1)

#guard decide (Admissible.stale 2 (groupInput false))
#guard decide (Admissible.stale 2 (groupInput true))
#guard NamesBelow 4 10 1 (groupInput false)
#guard Reference.saturation .cc (ofTrace (groupInput false ++ groupProbe))
#guard !Reference.saturation .cc (ofTrace (groupInput true ++ groupProbe))

private def layerChoices (hit : Bool) : Bands.Matrix 1 1 := fun _ => hit

private def layerInput (hit : Bool) := Layers.input (layerChoices hit)

private def layerProbe :=
  Layers.probe (w := 1) (m := 1) (0 : Fin 1) (0 : Fin 1) (0 : Fin 1)

#guard decide (Admissible.stale 2 (layerInput false))
#guard decide (Admissible.stale 2 (layerInput true))
#guard NamesBelow 3 1 2 (layerInput false)
#guard Reference.saturation .cc (ofTrace (layerInput false ++ layerProbe))
#guard !Reference.saturation .cc (ofTrace (layerInput true ++ layerProbe))

#guard All.groupBits 4 1 4 == 2
#guard All.groupBits 8 2 8 == 8
#guard All.groupBits 16 4 16 == 64
#guard All.layerBits 2 2 == 0
#guard All.layerBits 4 4 == 2
#guard All.layerBits 8 8 == 8

#guard All.sharedBits 2 2 4 2 2 4 1 2 == 373
#guard All.readerBits 16 4 8 == 32
#guard All.roundBits 2 16 16 16 == 18
#guard All.bandBits 9 2 4 == 8
#guard All.targetBits 3 8 4 4 == 8
#guard All.oneBits 3 4 7 == 43
#guard All.subsetBits 4 16 8 == 32
#guard All.tagBound 2 12 4 128 == 1728
#guard All.lowerAt 2 12 4 128 == 1728
#guard All.lowerBits 8 4 2 2 == 4
#guard All.growth 8 4 2 2 == 63
#guard All.lowerBits 2 16 16 16 == 224
#guard All.growth 2 16 16 16 == 1281
#guard All.Covered 2 1024 1024 1024
#guard All.Covered 8 16384 1024 128
#guard All.Covered 2 12 4 128
#guard All.Covered 8 2 16 32
#guard All.Covered 4 1 1024 8
#guard All.Covered 16 1024 16384 1024
#guard All.Covered 64 64 64 512
#guard All.Covered 2 1024 1024 128
#guard All.Covered 256 1 256 65536
#guard All.Covered 2 51 306 51
#guard ¬ All.Covered 2 51 307 51
#guard ¬ All.Covered 2 33 65 67
#guard ¬ All.Covered 33 1 33 7

#guard separates 2 4 2 4 (Tags.limited 1 (fun _ : (Fin 1 × Fin 1) × Fin 2 => false))
  (Tags.limited 1 (fun _ : (Fin 1 × Fin 1) × Fin 2 => true))
  (Tags.probeFrom 1 (((0,0),0) : Tags.Link 1 1) (0 : Fin 2))

#guard (All.positionsOfLength 2 1).card == 16
#guard All.lengthBits 8 8 8 3 == 193
#guard All.width 8 8 == 2
#guard All.width 8 1 == 0
#guard All.layerBits 8 8 == 8
#guard All.layerBits 8 1 == 0
#guard All.partialTags 2 4 2 4 == 2
#guard All.extendedLower 2 1 2 3 == 2
#guard All.extendedGrowth 2 1 2 3 == 14
#guard All.Extended 33 1 33 7
#guard All.Extended 33 1 1056 12
#guard ¬ All.Extended 33 1 1057 12
#guard All.Extended 2 33 65 67
#guard All.Extended 2 97 192 195
#guard All.Extended 2 97 6208 195
#guard ¬ All.Extended 2 97 6209 195
#guard All.Extended 2 49 3136 50
#guard ¬ All.Extended 2 49 3137 50
#guard All.Extended 2 51 3264 51
#guard ¬ All.Extended 2 51 3265 51

end IsolationMonitoring.Optimal.CC.Window.Few
