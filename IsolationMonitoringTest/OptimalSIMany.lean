module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Executable checks of Snapshot Isolation with many keys

`agrees` tests the promise and compares the checker with search on every prefix.
The inputs include lost update, write skew, long fork, reads without writers and
transactions that read an old version before or after its child arrives.
The probes distinguish inputs that differ in their known versions or in one path.
Long inputs test the number of state entries and state equality after repeated reads.
`OrderInputs` supplies the kernel tests of the SI and SER checkers for many keys.
The tests compare states after different orders of arrivals and writes.
-/

namespace IsolationMonitoring.OrderInputs

/-- Session `k` writes value 0 to key `k`. -/
@[expose] public def seed (k : ℕ) : Arrival ℕ ℕ := ⟨k, ⟨[.write k 0]⟩⟩

/-- Write value 0 to keys `i` and `j` in one transaction, in that order. -/
@[expose] public def both (i j : ℕ) : Arrival ℕ ℕ := ⟨0, ⟨[.write i 0, .write j 0]⟩⟩

/-- Session `s` updates key 0 after the first write in session 0. -/
@[expose] public def updated (s : ℕ) : List (Arrival ℕ ℕ) :=
  [seed 0, OnlineChecker.Probe.updateProbe s 0 0 1]

/-- Read the first versions of keys 0 and 1. Then write value 1 to keys `i` and `j`. -/
@[expose] public def twoUpdates (i j : ℕ) : List (Arrival ℕ ℕ) :=
  [both 0 1, ⟨1, ⟨[.read 0 0, .read 1 0, .write i 1, .write j 1]⟩⟩]

open Admissible Probes

example : updateStale 1 [seed 0, seed 1] ∧ updateStale 1 [seed 1, seed 0] ∧
    updateStale 1 [both 0 1] ∧ updateStale 1 [both 1 0] := by decide +kernel

example : updateStale 1 (twoUpdates 0 1) ∧ updateStale 1 (twoUpdates 1 0) := by decide +kernel

example : updateStale 1 (updated 0 ++ [read 1 (0, 1)]) ∧
    updateStale 2 (updated 0 ++ [read 1 (0, 0)]) ∧
    updateStale 2 (updated 1 ++ [read 1 (0, 0)]) := by decide +kernel

example : ¬ updateStale 1 (updated 0 ++ [read 1 (0, 0)]) ∧
    ¬ updateStale 1 (updated 1 ++ [read 1 (0, 0)]) := by decide

end IsolationMonitoring.OrderInputs

namespace IsolationMonitoring.OptimalSIMany

open Admissible History Optimal.SI.Many
open Probes (read update)

/-! ### State equality and a read of the old version in session 1 -/

open OrderInputs

example : siChecker.run [seed 0, seed 1] = siChecker.run [seed 1, seed 0] := by decide +kernel
example : siChecker.run [both 0 1] = siChecker.run [both 1 0] := by decide +kernel
example : siChecker.run (twoUpdates 0 1) = siChecker.run (twoUpdates 1 0) := by decide +kernel
example : siChecker.run (updated 0) ≠ siChecker.run (updated 1) := by decide +kernel
example : siChecker.verdictAfter (updated 0 ++ [read 1 (0, 0)]) = true := by decide +kernel
example : siChecker.verdictAfter (updated 1 ++ [read 1 (0, 0)]) = false := by decide +kernel

example : siChecker.run (updated 0 ++ [read 1 (0, 0)]) = siChecker.run (updated 0) := by
  decide +kernel
example : siChecker.run (updated 0 ++ [read 1 (0, 1)]) ≠ siChecker.run (updated 0) := by
  decide +kernel

example : siChecker.run [seed 0, seed 1] = siChecker.run [seed 1, seed 0] ∧
    siChecker.run [both 0 1] = siChecker.run [both 1 0] := by decide

/-- Each prefix is in `resolvedUpdate` and gives equal verdicts. -/
def agrees (l : List (Arrival ℕ ℕ)) : Bool :=
  l.inits.all fun p => decide (resolvedUpdate p) &&
    (siChecker.verdictAfter p == Reference.search .si (ofTrace p))

#guard agrees Examples.lostUpdate.arrivals
#guard decide (noBlindOverwrite Examples.lostUpdate.arrivals)
#guard Reference.search .cc Examples.lostUpdate
#guard !siChecker.verdictAfter Examples.lostUpdate.arrivals
#guard agrees Examples.writeSkew.arrivals
#guard decide (noBlindOverwrite Examples.writeSkew.arrivals)
#guard siChecker.verdictAfter Examples.writeSkew.arrivals
#guard !Reference.search .ser Examples.writeSkew

/-- The two updates read the initial values. The readers see the updates in opposite orders. -/
def longFork (early : Bool) : List (Arrival ℕ ℕ) :=
  let y : Arrival ℕ ℕ := ⟨2, ⟨[.read 1 0, .write 1 1]⟩⟩
  let r : Arrival ℕ ℕ := ⟨3, ⟨[.read 0 1, .read 1 0]⟩⟩
  [⟨0, Examples.init⟩, ⟨1, ⟨[.read 0 0, .write 0 1]⟩⟩] ++
    (if early then [r, y] else [y, r]) ++ [⟨4, ⟨[.read 1 1, .read 0 0]⟩⟩]

#guard [true, false].all fun early =>
  let l := longFork early
  agrees l && decide (noBlindOverwrite l) &&
    siChecker.verdictAfter l.dropLast && !siChecker.verdictAfter l

/-- The child of version `(0, 0)` reaches the specified port after the given prefix. -/
def reaches (n : ℕ) (q : Port) : Bool :=
  match siChecker.run ((longFork true).take n) with
  | none => false
  | some c => decide (((0, 0), q) ∈ c.paths)

#guard !reaches 2 (.group (1, 0))
#guard reaches 3 (.group (1, 0))
#guard !reaches 4 (.group (1, 0))
#guard reaches 4 (.writer (1, 1))

/-- An update reads a value without a writer. A later reader goes back one version. -/
def unknown : List (Arrival ℕ ℕ) :=
  [⟨0, Examples.init⟩, ⟨1, ⟨[.read 0 7, .read 0 0, .write 0 1]⟩⟩,
   ⟨2, ⟨[.read 0 1, .read 1 8]⟩⟩, ⟨2, ⟨[]⟩⟩, ⟨2, ⟨[.read 0 0]⟩⟩]

#guard agrees unknown
#guard !decide (noBlindOverwrite unknown)
#guard siChecker.verdictAfter unknown.dropLast
#guard !siChecker.verdictAfter unknown

/-- Three updates have a cycle of anti-dependencies. SI permits this cycle. -/
def threeUpdates : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 0, .write 1 0, .write 2 0]⟩⟩,
   ⟨1, ⟨[.read 0 0, .read 1 0, .write 0 1]⟩⟩,
   ⟨2, ⟨[.read 1 0, .read 2 0, .write 1 1]⟩⟩,
   ⟨3, ⟨[.read 2 0, .read 0 0, .write 2 1]⟩⟩]

#guard agrees threeUpdates
#guard siChecker.verdictAfter threeUpdates

/-- A reader sees the first update before a child arrives for key 1. -/
def threeKeys : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 0, .write 1 0, .write 2 0]⟩⟩,
   ⟨1, ⟨[.read 0 0, .write 0 1, .read 2 0, .write 2 1]⟩⟩,
   ⟨2, ⟨[.read 2 1, .read 1 0]⟩⟩, ⟨3, ⟨[.read 1 0, .write 1 1]⟩⟩,
   ⟨4, ⟨[.read 1 1, .read 0 0]⟩⟩]

#guard agrees threeKeys
#guard siChecker.verdictAfter threeKeys.dropLast
#guard !siChecker.verdictAfter threeKeys

/-- Two sessions can read either key or update it from its initial value. -/
def alphabet : List (Arrival ℕ ℕ) :=
  [0, 1].flatMap fun s => [0, 1].flatMap fun k =>
    [⟨s, ⟨[.read k 0]⟩⟩, ⟨s, ⟨[.read k 1]⟩⟩, ⟨s, ⟨[.read k 0, .write k 1]⟩⟩]

/-- All prefixes in `resolvedUpdate` with initialization and up to `n` more arrivals
from `alphabet`. -/
def inputs : ℕ → List (List (Arrival ℕ ℕ))
  | 0 => [[⟨2, Examples.init⟩]]
  | n + 1 =>
    let prev := inputs n
    prev ++ (prev.filter (·.length = n + 1)).flatMap fun l =>
      alphabet.filterMap fun a =>
        if resolvedUpdate (l ++ [a]) then some (l ++ [a]) else none

#guard (inputs 3).length = 1389
#guard (inputs 3).all fun l => siChecker.verdictAfter l == Reference.search .si (ofTrace l)

/-- Both extensions pass `agrees`. The checker first rejects the left extension
at its final arrival and accepts the right extension. -/
def separates (l r w : List (Arrival ℕ ℕ)) : Bool :=
  agrees (l ++ w) && agrees (r ++ w) && siChecker.verdictAfter (l ++ w).dropLast &&
    !siChecker.verdictAfter (l ++ w) && siChecker.verdictAfter (r ++ w)

/-- The update can resolve different reads on the two inputs. -/
def versionProbe : List (Arrival ℕ ℕ) := [update 0 0 0 1 2, read 0 (0, 0)]

#guard separates [⟨0, ⟨[.write 0 0]⟩⟩] [⟨0, ⟨[.write 0 1]⟩⟩] versionProbe
#guard separates [⟨0, ⟨[.write 0 0]⟩⟩] [] versionProbe

/-- The two states differ only in the path from the child of version `(0, 0)` to `q`.
The common continuation `w` detects that path. -/
def testsPath (q : Port) (l r w : List (Arrival ℕ ℕ)) : Bool :=
  match siChecker.run l, siChecker.run r with
  | some c, some d =>
    decide (c.known = d.known ∧ ((0, 0), q) ∉ d.paths ∧
      c.paths = insert ((0, 0), q) d.paths) && separates l r w
  | _, _ => false

/-- The child of the initial version of key 0 writes value 1 in session 1. -/
def base : List (Arrival ℕ ℕ) := (longFork true).take 2

#guard testsPath (.session 2) (base ++ [read 2 (0, 1)]) base [read 2 (0, 0)]

/-- The writer of key 1 can also read the new version of key 0. The last transaction
reads both new versions so that the session and group columns agree. -/
def writerInput (extra : List (Op ℕ ℕ)) : List (Arrival ℕ ℕ) :=
  base ++ [⟨2, ⟨[.read 1 0] ++ extra ++ [.write 1 1]⟩⟩,
    ⟨2, ⟨[.read 0 1, .read 1 1]⟩⟩]

#guard testsPath (.writer (1, 1)) (writerInput [.read 0 1]) (writerInput [])
  [read 3 (1, 1), read 3 (0, 0)]

#guard testsPath (.group (1, 0)) ((longFork true).take 3) (base ++ [read 3 (0, 1)])
  [update 2 1 0 0 1, read 2 (0, 0)]

/-- After initialization and two updates, four sessions take turns reading
both current versions and a value without a writer. -/
def longInput : List (Arrival ℕ ℕ) :=
  (longFork false).take 3 ++ (List.range 300).map fun i =>
    ⟨i % 4, ⟨[.read 0 1, .read 1 1, .read 2 2]⟩⟩

#guard longInput.length = 303
#guard decide (Optimal.Bounded 4 longInput)
#guard decide (resolvedUpdate longInput)
#guard siChecker.verdictAfter longInput
#guard match siChecker.run longInput with
  | none => false
  | some c => c.known.card == 4 && c.paths.card == 14

/-- Session 2 reads the new version of key 0 in each of `n` transactions. -/
def repeatedReads (n : ℕ) : List (Arrival ℕ ℕ) :=
  base ++ List.replicate n (read 2 (0, 1))

#guard decide (noBlindOverwrite (repeatedReads 200))
#guard siChecker.verdictAfter (repeatedReads 200)
#guard decide (siChecker.run (repeatedReads 1) ≠ siChecker.run base)
#guard decide (siChecker.run (repeatedReads 200) = siChecker.run (repeatedReads 1))

end IsolationMonitoring.OptimalSIMany
