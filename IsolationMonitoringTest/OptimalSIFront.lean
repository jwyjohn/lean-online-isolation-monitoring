module

public import IsolationMonitoring
import IsolationMonitoringTest.OptimalSIMany
meta import IsolationMonitoring

/-!
# State equality, long inputs and probes for the SI front checker

The kernel tests compare states at depths one and two. The other tests use depth two,
with one check of the empty window at depth zero.
`longInput` updates both keys three times. Session 1 reads
the two newest values after each update. `boundedRun` checks the number of entries after
each arrival. The equality checks compare the finite maps after repeated reads.
The probes test window order and paths to sessions and versions.
`probe` tests the reader group of key 1 after reads in opposite orders.
With two values on two keys, both read orders give different states and the same verdict.
-/

namespace IsolationMonitoring.OptimalSIFront

open SI.Front

/-! ### Orders of arrivals and writes, and the session of an update -/

section

open OrderInputs Probes

example : (checker ℕ ℕ 1).run [seed 0, seed 1] = (checker ℕ ℕ 1).run [seed 1, seed 0] := by
  decide +kernel
example : (checker ℕ ℕ 1).run [both 0 1] = (checker ℕ ℕ 1).run [both 1 0] := by decide +kernel
example : (checker ℕ ℕ 1).run [seed 0] ≠ (checker ℕ ℕ 1).run (updated 0) := by decide +kernel
example : (checker ℕ ℕ 1).verdictAfter (updated 0 ++ [read 1 (0, 1)]) = true := by
  decide +kernel

-- At depth one every admissible input satisfies SI.
example (l : List (Arrival ℕ ℕ)) (hl : Admissible.updateStale 1 l) :
    (checker ℕ ℕ 1).verdictAfter l = true :=
  (monitors_updateStale 1 l hl).mpr (sat_small .si le_rfl hl)

example : (checker ℕ ℕ 2).run [seed 0, seed 1] = (checker ℕ ℕ 2).run [seed 1, seed 0] := by
  decide +kernel
example : (checker ℕ ℕ 2).run [both 0 1] = (checker ℕ ℕ 2).run [both 1 0] := by decide +kernel
example : (checker ℕ ℕ 2).run (twoUpdates 0 1) = (checker ℕ ℕ 2).run (twoUpdates 1 0) := by
  decide +kernel
example : (checker ℕ ℕ 2).run (updated 0) ≠ (checker ℕ ℕ 2).run (updated 1) := by
  decide +kernel
example : (checker ℕ ℕ 2).verdictAfter (updated 0 ++ [read 1 (0, 0)]) = true := by
  decide +kernel
example : (checker ℕ ℕ 2).verdictAfter (updated 1 ++ [read 1 (0, 0)]) = false := by
  decide +kernel
example : (checker ℕ ℕ 2).run (updated 0 ++ [read 1 (0, 0)]) =
    (checker ℕ ℕ 2).run (updated 0) := by decide +kernel
example : (checker ℕ ℕ 2).run (updated 0 ++ [read 1 (0, 1)]) ≠
    (checker ℕ ℕ 2).run (updated 0) := by decide +kernel

example : (checker ℕ ℕ 1).run [seed 0, seed 1] = (checker ℕ ℕ 1).run [seed 1, seed 0] := by
  decide
example : (checker ℕ ℕ 1).run [both 0 1] = (checker ℕ ℕ 1).run [both 1 0] := by decide
example : (checker ℕ ℕ 2).run [seed 0, seed 1] = (checker ℕ ℕ 2).run [seed 1, seed 0] := by
  decide
example : (checker ℕ ℕ 2).run [both 0 1] = (checker ℕ ℕ 2).run [both 1 0] := by decide

end

/-! ### Two keys and long inputs -/

/-- Write the first version of both keys. -/
def initial : Arrival ℕ ℕ := ⟨0, ⟨[.write 0 0, .write 1 0]⟩⟩

/-- Read the current values and write their successors. -/
def updateBoth (v : ℕ) : Arrival ℕ ℕ :=
  ⟨0, ⟨[.read 0 v, .read 1 v, .write 0 (v + 1), .write 1 (v + 1)]⟩⟩

/-- Read one version of each key in session 1. -/
def readBoth (v : ℕ) : Arrival ℕ ℕ := ⟨1, ⟨[.read 0 v, .read 1 v]⟩⟩

/-- Three update transactions and 297 read-only transactions follow the initial transaction.
The 301 transactions contain 600 read operations. -/
def longInput : List (Arrival ℕ ℕ) :=
  initial :: (List.range 3).flatMap fun v => updateBoth v :: List.replicate 99 (readBoth (v + 1))

/-- Check acceptance and all three bounds of `state_size` at each step for two keys,
two sessions and a window of size two. -/
def boundedRun (l : List (Arrival ℕ ℕ)) : Bool :=
  let c := checker ℕ ℕ 2
  let check := fun (p : Option (Core ℕ ℕ) × Bool) (a : Arrival ℕ ℕ) =>
    let state := c.step p.1 a
    let ok := match state with
      | none => false
      | some σ => decide (σ.windows.keys.card ≤ 2 ∧
          (∑ k ∈ σ.windows.keys, (σ.window k).length) ≤ 2 * 2 ∧
          σ.lags.keys.card ≤ (2 + (2 * 2 + 2)) * 2)
    (state, p.2 && ok)
  (l.foldl check (c.init, true)).2

#guard longInput.length = 301
#guard (longInput.flatMap fun a => a.txn.extReads).length = 600
#guard decide (SI.Within 2 2 4 2 longInput)
#guard (checker ℕ ℕ 2).verdictAfter longInput
#guard boundedRun longInput
#guard match (checker ℕ ℕ 2).run longInput with
  | none => false
  | some σ => σ.window 0 == [3, 2] && σ.window 1 == [3, 2]

/-- A session reads the two updated versions `n` times. -/
def repeatedReads (n : ℕ) : List (Arrival ℕ ℕ) :=
  [initial, updateBoth 0] ++ List.replicate n (readBoth 1)

#guard decide ((checker ℕ ℕ 2).run (repeatedReads 1) ≠ (checker ℕ ℕ 2).run (repeatedReads 0))
#guard decide ((checker ℕ ℕ 2).run (repeatedReads 200) = (checker ℕ ℕ 2).run (repeatedReads 1))

/-! ### Writers with no parent and paths to reader groups -/

#guard decide ((checker ℕ ℕ 2).run [initial] =
  (checker ℕ ℕ 2).run [{ initial with sid := 1 }])
#guard decide ((checker ℕ ℕ 2).run [initial, updateBoth 0] =
  (checker ℕ ℕ 2).run [initial, updateBoth 0, { readBoth 1 with sid := 0 }])

/-- Two sessions update different keys. Session 2 reads value 1 of key `i` and then
value 1 of key `j` in separate arrivals. -/
def readOrder (i j : ℕ) : List (Arrival ℕ ℕ) :=
  [initial, ⟨0, ⟨[.read 0 0, .write 0 1]⟩⟩, ⟨1, ⟨[.read 1 0, .write 1 1]⟩⟩,
    ⟨2, ⟨[.read i 1]⟩⟩, ⟨2, ⟨[.read j 1]⟩⟩]

/-- Session 3 writes a fresh value on key 1 and reads the old version of key 0. -/
def probe : List (Arrival ℕ ℕ) :=
  [⟨3, ⟨[.read 1 1, .write 1 2]⟩⟩, ⟨3, ⟨[.read 0 0]⟩⟩]

#guard decide (SI.Within 2 2 2 3 (readOrder 0 1) ∧ SI.Within 2 2 2 3 (readOrder 1 0))
#guard decide ((checker ℕ ℕ 2).run (readOrder 0 1) ≠ (checker ℕ ℕ 2).run (readOrder 1 0))
#guard decide (SI.Within 2 2 3 4 (readOrder 0 1 ++ probe) ∧
  SI.Within 2 2 3 4 (readOrder 1 0 ++ probe))
#guard !(checker ℕ ℕ 2).verdictAfter (readOrder 0 1 ++ probe)
#guard (checker ℕ ℕ 2).verdictAfter (readOrder 1 0 ++ probe)

/-! ### Relative exactness -/

#guard decide ((checker ℕ ℕ 0).run [initial] = (checker ℕ ℕ 0).run [])

/-- Start with two versions of key 0. The next update removes the older one. -/
def eviction (v w : ℕ) : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 v]⟩⟩, updateProbe 0 0 v w, updateProbe 1 0 0 2]

#guard decide (Admissible.updateStale 2 (eviction 0 1) ∧ Admissible.updateStale 2 (eviction 1 0))
#guard decide (Admissible.updateStale 2 (eviction 0 1 ++ [readProbe 2 0 1]))
#guard !decide (Admissible.updateStale 2 (eviction 1 0 ++ [readProbe 2 0 1]))

/-- Session 1 reads a version and then the parent of the newest version. -/
def sessionProbe (v : ℕ) : List (Arrival ℕ ℕ) :=
  [initial, updateProbe 0 0 0 1, readProbe 1 0 v, readProbe 1 0 0]

#guard decide (Admissible.updateStale 2 (sessionProbe 0) ∧
  Admissible.updateStale 2 (sessionProbe 1))
#guard (checker ℕ ℕ 2).verdictAfter (sessionProbe 0)
#guard !(checker ℕ ℕ 2).verdictAfter (sessionProbe 1)

/-- The updates use one or two sessions. Session 2 tests the path between the writers. -/
def versionProbe (s : ℕ) : List (Arrival ℕ ℕ) :=
  [initial, updateProbe 0 0 0 1, updateProbe s 1 0 1, readProbe 2 1 1, readProbe 2 0 0]

#guard decide (Admissible.updateStale 2 (versionProbe 0) ∧
  Admissible.updateStale 2 (versionProbe 1))
#guard !(checker ℕ ℕ 2).verdictAfter (versionProbe 0)
#guard (checker ℕ ℕ 2).verdictAfter (versionProbe 1)

#guard decide ((checker (Fin 2) (Fin 2) 2).run (finiteReadOrder 0 1) ≠
  (checker (Fin 2) (Fin 2) 2).run (finiteReadOrder 1 0))
#guard match (checker (Fin 2) (Fin 2) 2).run (finiteReadOrder 0 1),
    (checker (Fin 2) (Fin 2) 2).run (finiteReadOrder 1 0) with
  | some σ, some τ => decide (σ.front (.readers 1) 0 = some 0 ∧ τ.front (.readers 1) 0 = none)
  | _, _ => false

end IsolationMonitoring.OptimalSIFront
