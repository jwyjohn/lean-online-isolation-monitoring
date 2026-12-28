module

public import IsolationMonitoringTest.Staleness
meta import IsolationMonitoringTest.Staleness
meta import IsolationMonitoring

/-!
# Executable checks of the memory lower bound for arrival staleness

* `checkWindow` compares the exact window condition with `isStale` at each small bound.
* `checkVerdicts` compares `Reference.search` with the expected verdicts for all six levels.
  It also checks `Reference.saturation` for RC, RA, and CC.
* `checkOrderProbes` tests both forms of `orderProbe` and the probe `separateReads`.
* `checkSessionProbes` tests each writer order and each choice of the optional read.
* `raResponses` gives six different lists of verdicts for a window of size three.
* The examples check the two state counts and the bit thresholds on the smaller input sets.
-/

@[expose] public section

namespace IsolationMonitoring.Staleness.LowerBoundTest

open OneKey Window Sessions

/-- Compare the two reference checkers with the expected verdicts, from RC to SER. -/
def checkVerdicts (l : List (Arrival ℕ ℕ)) (expected : List Bool) : Bool :=
  let H := History.ofTrace l
  (Level.all.map fun I => Reference.search I H) == expected &&
    ((Level.all.take 3).map fun I => Reference.saturation I H) == expected.take 3

/-- Check each window size from zero through one more than the minimum size. -/
def checkWindow (l : List (Arrival ℕ ℕ)) (minimum : ℕ) : Bool :=
  (List.range (minimum + 2)).all fun d => isStale d l == decide (minimum ≤ d)

/-! ### The oldest version -/

#guard checkWindow (u (Equiv.refl (Fin 0))) 0
#guard checkWindow (writes [0, 1] ++ rcCont 0 1) 2
#guard checkWindow (writes [0, 1] ++ raCont 0 1 2) 2
#guard checkWindow (writes [1, 0] ++ raCont 0 1 2) 3
#guard checkWindow (writes [1, 0] ++ raCont 0 1 5) 3
#guard !isStale 3 (writes [1, 0] ++ raCont 0 1 0)
#guard orderProbeVersions .rc 3 = 3
#guard [Level.ra, .cc, .pc, .si, .ser].all fun I => orderProbeVersions I 3 = 4
#guard [Level.ra, .cc, .pc, .si, .ser].all fun I =>
  orderProbe I (0 : Fin 2) 1 = raCont 0 1 2

/-- Test each order and each pair of read values, including two equal values. -/
def checkOrderProbes (N : ℕ) : Bool :=
  (permsOfList (List.finRange N)).all fun π =>
    checkWindow (u π) 0 && versions (u π) 0 == (order π).reverse &&
    (List.finRange N).all fun x => (List.finRange N).all fun y =>
      let i := (order π).idxOf x.val
      let j := (order π).idxOf y.val
      let rc := u π ++ orderProbe .rc x y
      let ra := u π ++ orderProbe .ra x y
      let cc := u π ++ separateReads x y
      let last := decide (x = y ∧ i + 1 = N)
      checkWindow rc (max (N - i) (N - j)) &&
      checkWindow ra (max (N - i) (N + 1 - j)) &&
      checkWindow cc (max (N - i) (N - j)) &&
      checkVerdicts rc (decide (i ≤ j) :: List.replicate 5 last) &&
      checkVerdicts ra (true :: List.replicate 5 (decide (i < j))) &&
      checkVerdicts cc (true :: true :: List.replicate 4 (decide (i ≤ j)))

#guard checkOrderProbes 1
#guard checkOrderProbes 2
#guard checkOrderProbes 3

/-! ### The optional read in session 2 -/

/-- The input limits are decidable by a check of each arrival and each operation. -/
local instance (d : ℕ) (l : List (Arrival ℕ ℕ)) : Decidable (smallInput d l) := by
  unfold smallInput
  infer_instance

#guard smallInput 0 [⟨2, ⟨[]⟩⟩]
#guard ¬ smallInput 0 [⟨3, ⟨[]⟩⟩]
#guard ¬ smallInput 2 (writes [0, 2])
#guard ¬ smallInput 2 [⟨0, ⟨[.read 0 0, .read 0 0, .read 0 0]⟩⟩]
#guard ¬ smallInput 2 (List.replicate 5 ⟨0, ⟨[]⟩⟩)

/-- Check the input limits and the verdicts for both probes with the optional read. -/
def checkSessionProbe (d : ℕ) (l : List (Arrival ℕ ℕ)) (expected : Bool) : Bool :=
  isStale d l && decide (smallInput d l) &&
    checkVerdicts l (true :: List.replicate 5 expected)

/-- For each prefix, test the writer order in session 1 and the optional read in session 2. -/
def checkSessionProbes (N : ℕ) : Bool :=
  (permsOfList (List.finRange N)).all fun π =>
    (none :: (List.finRange N).map some).all fun z =>
      let l := sessionPrefix (z, π)
      isStale (N + 1) l && versions l 0 == (order π).reverse &&
      (List.finRange N).all fun y =>
        let expected := match z with
          | none => true
          | some x => decide (π.symm x < π.symm y)
        checkSessionProbe (N + 1) (l ++ readAfterWrite y) expected &&
        (List.finRange N).all fun x =>
          checkSessionProbe (N + 1) (l ++ raCont x y N) (decide (π.symm x < π.symm y))

#guard checkSessionProbes 0
#guard checkSessionProbes 1
#guard checkSessionProbes 2
#guard probeWriter (none : Option (Fin 2)) = writeTxn 2
#guard probeWriter (some (1 : Fin 2)) = ⟨[.read 0 1, .write 0 2]⟩

/-- One test of the writer order and two tests of the optional read distinguish six prefixes. -/
def raResponses : List (List Bool) :=
  (permsOfList (List.finRange 2)).flatMap fun π =>
    [none, some 0, some 1].map fun z =>
      let l := sessionPrefix (z, π)
      [raCont 0 1 2, readAfterWrite (0 : Fin 2), readAfterWrite (1 : Fin 2)].map fun w =>
        Reference.saturation .ra (History.ofTrace (l ++ w))

#guard raResponses.dedup.length = Nat.factorial 3

/-! ### State counts and bit thresholds -/

example (I : Level) : {l | distinguishingPrefixes I 0 l}.Finite :=
  finite_distinguishingPrefixes I 0

example : ((Reference.search .rc : OfflineChecker ℕ ℕ).rerun.run ''
    {l | writerPrefixes 3 l}).ncard = 6 :=
  ncard_run_writerPrefixes (I := .rc) (N := 3) (d := 3) le_rfl
    ((Reference.search_decides .rc).rerun_monitors.mono fun _ _ => trivial)

example : ((Reference.search .ra : OfflineChecker ℕ ℕ).rerun.run ''
    {l | distinguishingPrefixes .ra 3 l}).ncard = 6 :=
  ncard_run_distinguishingPrefixes (d := 3) (by decide)
    ((Reference.search_decides .ra).rerun_monitors.mono fun _ _ => trivial)

example : ∃ C : OnlineChecker ℕ ℕ, Finite C.State ∧ C.Monitors .rc (oneSessionInputs 2) ∧
    C.UsesBits (writerPrefixes 2) 1 := by
  obtain ⟨C, hf, hc⟩ := exists_finite_monitors_oneSessionInputs 2
  exact ⟨C, hf, hc, (rc_usesBits_writerPrefixes_iff hc).mpr (by decide)⟩

example : ∃ C : OnlineChecker ℕ ℕ, Finite C.State ∧ C.Monitors .cc (oneOperationInputs 2) ∧
    C.UsesBits (writerPrefixes 2) 1 := by
  obtain ⟨C, hf, hc⟩ := exists_finite_monitors_oneOperationInputs .cc 2
  exact ⟨C, hf, hc, (cc_usesBits_writerPrefixes_iff le_rfl hc).mpr (by decide)⟩

end IsolationMonitoring.Staleness.LowerBoundTest
