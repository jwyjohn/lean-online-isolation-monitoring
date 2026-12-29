module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Executable checks of Snapshot Isolation with many keys

`agrees` tests the promise and compares the checker with search on every prefix.
The inputs include lost update, write skew, long fork, reads without writers and
transactions that read an old version before or after its child arrives.
-/

namespace IsolationMonitoring.OptimalSIMany

open Admissible History Optimal.SI.Many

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

end IsolationMonitoring.OptimalSIMany
