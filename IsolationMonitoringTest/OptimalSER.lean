module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Executable checks for Serializability without blind overwrites

`agrees` compares the port checker with the search checker on every prefix.
The examples include write skew, a fork, a read without a writer and a cycle with three keys.
Two pairs of inputs test the probes for versions and groups of readers.
-/

namespace IsolationMonitoring.OptimalSER

open History Admissible Optimal.SER

/-- Each prefix satisfies the promise and gives the same verdict for both checkers. -/
def agrees (l : List (Arrival ℕ ℕ)) : Bool :=
  l.inits.all fun p => decide (resolvedUpdate p) &&
    (serChecker.verdictAfter p == Reference.search .ser (ofTrace p))

#guard agrees writeSkew
#guard decide (noBlindOverwrite writeSkew)
#guard Reference.search .si (ofTrace writeSkew)
#guard !serChecker.verdictAfter writeSkew
#guard serChecker.verdictAfter (writeSkew.take 2)
#guard agrees Examples.lostUpdate.arrivals
#guard !serChecker.verdictAfter Examples.lostUpdate.arrivals

/-- An update reads one value without a writer and one current version. -/
def unknown : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 1]⟩⟩, ⟨1, ⟨[.read 0 7, .read 0 1, .write 0 2]⟩⟩,
   ⟨2, ⟨[.read 0 1]⟩⟩, ⟨2, ⟨[.read 0 2]⟩⟩, ⟨2, ⟨[.read 0 1]⟩⟩]

#guard agrees unknown
#guard !decide (noBlindOverwrite unknown)
#guard serChecker.verdictAfter unknown.dropLast
#guard !serChecker.verdictAfter unknown

/-- Three sessions read and update different keys. The anti-dependencies form a cycle. -/
def cycle : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 0, .write 1 0, .write 2 0]⟩⟩,
   ⟨1, ⟨[.read 0 0, .read 1 0, .write 0 1]⟩⟩,
   ⟨2, ⟨[.read 1 0, .read 2 0, .write 1 1]⟩⟩,
   ⟨3, ⟨[.read 2 0, .read 0 0, .write 2 1]⟩⟩]

#guard agrees cycle
#guard serChecker.verdictAfter cycle.dropLast
#guard !serChecker.verdictAfter cycle

/-- The update reads both candidate values. The last read tests whether 0 has a writer. -/
def versionProbe (v : ℕ) : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 v]⟩⟩, update 1 0 0 1 2, read 2 (0, 2), read 2 (0, 0)]

#guard agrees (versionProbe 0)
#guard agrees (versionProbe 1)
#guard !serChecker.verdictAfter (versionProbe 0)
#guard serChecker.verdictAfter (versionProbe 1)

/-- Session 2 tests whether the writer of the second version of key 0 read key 1. -/
def groupProbe (ops : List (Op ℕ ℕ)) : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 0, .write 1 0]⟩⟩,
   ⟨1, ⟨[.read 0 0] ++ ops ++ [.write 0 1]⟩⟩, update 2 1 0 0 1, read 2 (0, 0)]

#guard agrees (groupProbe [.read 1 0])
#guard agrees (groupProbe [])
#guard !serChecker.verdictAfter (groupProbe [.read 1 0])
#guard serChecker.verdictAfter (groupProbe [])

end IsolationMonitoring.OptimalSER
