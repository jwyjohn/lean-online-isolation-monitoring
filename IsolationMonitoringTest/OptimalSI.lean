module

public import IsolationMonitoring
public import IsolationMonitoringTest.Staleness
meta import IsolationMonitoring
meta import IsolationMonitoringTest.Staleness

/-!
# Executable checks for Snapshot Isolation and Serializability

The checks run the one-key checker, the front checker, the search checker, and the
decision procedures of the input conditions. A wrong result makes `lake test` fail.

## Main definitions

* `OptimalSI.verdicts l`: the verdicts of the search checker for the six levels, from RC to SER.
* `OptimalSI.chain l` gives the verdict of the one-key checker after the input `l`.
* `OptimalSI.rd1`, `OptimalSI.wr1`, `OptimalSI.upd`, `OptimalSI.rd2`: arrivals with one key.
* `OptimalSI.alphabet S N`: selected arrivals of `S` sessions with values from `1` to `N`.
* `OptimalSI.inputs al n`: the inputs without a late writer of length at most `n` from the
  arrivals `al`.
* `OptimalSI.agrees ls`: on each input of `ls`, the one-key checker gives the verdict of the search
  checker for Snapshot Isolation and for Serializability.
* `OptimalSI.chainAnswers` and `OptimalSI.canonical` test equality of the chain states
  for the values and sessions of `alphabet 2 2`.
* `OptimalSI.updates` and `OptimalSI.repeatedReads` give long inputs for the one-key checker.
* `OptimalSI.frontAgrees d l` checks the promise and the front checker at each prefix.

## Kinds of checks

* The one-key checker and the search checker agree on each input of a small family.
* Equal query answers give equal states. Repeated reads give the same state as one read.
* The kernel compares states after two orders of independent arrivals or of internal writes.
* Probes test for a version and for membership of two versions in one chain.
* Lost update with one key: Causal Consistency and Prefix Consistency hold. Snapshot Isolation
  and Serializability do not hold, and the one-key checker reports a violation.
* Write skew with two keys: Snapshot Isolation holds, and Serializability does not hold.
* The front checker detects lost update, a long fork and a read of an older version in a session.
* Two reads in one transaction distinguish two write orders at Read Committed.
* The decision procedures of the input conditions.
-/

namespace IsolationMonitoring.OptimalSI

open History Examples
open Optimal.SI.OneKey (checker Core)

/-- The verdicts of the search checker for the six levels, from RC to SER. -/
def verdicts {κ : Type} [DecidableEq κ] (l : List (Arrival κ ℕ)) : List Bool :=
  Level.all.map fun I => Reference.search I (ofTrace l)

/-- The verdict of the one-key checker after the input `l`. -/
def chain (l : List (Arrival Unit ℕ)) : Bool := (checker ℕ).verdictAfter l

/-- Session `s` reads the value `v`. -/
def rd1 (s v : ℕ) : Arrival Unit ℕ := ⟨s, ⟨[.read () v]⟩⟩

/-- Session `s` writes the value `v`. -/
def wr1 (s v : ℕ) : Arrival Unit ℕ := ⟨s, ⟨[.write () v]⟩⟩

/-- Session `s` reads the value `u` and writes the value `v`. -/
def upd (s u v : ℕ) : Arrival Unit ℕ := ⟨s, ⟨[.read () u, .write () v]⟩⟩

/-- Session `s` reads the value `u` and then the value `v`. -/
def rd2 (s u v : ℕ) : Arrival Unit ℕ := ⟨s, ⟨[.read () u, .read () v]⟩⟩

/-- Use sessions below `S` and values from `1` to `N`. Include the empty transaction,
one read and one write as separate cases. Include a read of `u` with a write of `v`
only for `u ≠ v`, and two reads of `u` then `v` only for `u < v`. -/
def alphabet (S N : ℕ) : List (Arrival Unit ℕ) :=
  (List.range S).flatMap fun s =>
    let names := (List.range N).map (· + 1)
    ⟨s, ⟨[]⟩⟩ :: names.map (rd1 s) ++ names.map (wr1 s) ++
      (names.flatMap fun u => names.filterMap fun v => if u = v then none else some (upd s u v))
      ++ (names.flatMap fun u => names.filterMap fun v => if u < v then some (rd2 s u v) else none)

/-- The inputs without a late writer of length at most `n` from the arrivals `al`. -/
def inputs (al : List (Arrival Unit ℕ)) : ℕ → List (List (Arrival Unit ℕ))
  | 0 => [[]]
  | n + 1 =>
    let prev := inputs al n
    prev ++ (prev.filter (·.length = n)).flatMap fun l =>
      al.filterMap fun a =>
        if decide (Admissible.noLateWriter (l ++ [a])) then some (l ++ [a]) else none

/-- On each input of `ls`, the one-key checker gives the verdict of the search checker for Snapshot
Isolation and for Serializability. -/
def agrees (ls : List (List (Arrival Unit ℕ))) : Bool :=
  ls.all fun l =>
    chain l == Reference.search .si (ofTrace l) && chain l == Reference.search .ser (ofTrace l)

/-! ### The one-key checker and the search checker -/

#guard (inputs (alphabet 2 2) 3).length = 1825
#guard agrees (inputs (alphabet 2 2) 3)

/-! ### Equality of states and long inputs -/

/-- All four queries on values 1 and 2 and sessions 0 and 1. -/
def chainAnswers (σ : Core ℕ) :
    List (Option (ℕ × ℕ)) × List ℕ × List Bool × List (Option (ℕ × ℕ)) :=
  let vs := [1, 2]
  (vs.map σ.ver, vs.map σ.len, vs.flatMap fun p => vs.map (σ.before p), [0, 1].map σ.cur)

/-- Compare each state with the first state that gives the same answers. -/
def canonical (ls : List (List (Arrival Unit ℕ))) : Bool :=
  let states : List (Option (Core ℕ)) := ls.map (checker ℕ).run
  let rows := states.map fun o => (o.map chainAnswers, o)
  rows.all fun (a, σ) =>
    match rows.find? (fun row => row.1 == a) with
    | some (_, τ) => decide (σ = τ)
    | none => false

#guard canonical (inputs (alphabet 2 2) 3)
#guard decide ((checker ℕ).run [wr1 0 1, wr1 1 2] =
  (checker ℕ).run [wr1 1 2, wr1 0 1])

/-- Session 0 writes version 0 and then extends its chain by `n` updates. -/
def updates (n : ℕ) : List (Arrival Unit ℕ) :=
  wr1 0 0 :: (List.range n).map fun i => upd 0 i (i + 1)

/-- Session 1 reads the version of session 0 in `n` transactions. -/
def repeatedReads (n : ℕ) : List (Arrival Unit ℕ) :=
  wr1 0 0 :: List.replicate n (rd1 1 0)

#guard chain (updates 60)
#guard !chain (updates 60 ++ [rd1 0 59])
#guard chain (repeatedReads 200)
#guard decide ((checker ℕ).run (repeatedReads 1) ≠
  (checker ℕ).run (repeatedReads 0))
#guard decide ((checker ℕ).run (repeatedReads 200) =
  (checker ℕ).run (repeatedReads 1))

/-! ### State equality and an old read after an update -/

/-- The last of the two writes determines the version. -/
def writePair (i j : ℕ) : Arrival Unit ℕ := ⟨0, ⟨[.write () i, .write () j]⟩⟩

/-- The first two writes can change order. The last write determines the version. -/
def writeThree (i j : ℕ) : Arrival Unit ℕ :=
  ⟨0, ⟨[.write () i, .write () j, .write () 2]⟩⟩

/-- Session 0 orders two chains. Session `s` adds a child to the second chain. -/
def orderedUpdate (s : ℕ) : List (Arrival Unit ℕ) := [wr1 0 2, wr1 0 0, upd s 0 1]

example : Admissible.noLateWriter [wr1 0 0, wr1 1 1] ∧
    Admissible.noLateWriter [wr1 1 1, wr1 0 0] ∧ Admissible.noLateWriter [writeThree 0 1] ∧
    Admissible.noLateWriter [writeThree 1 0] := by decide +kernel
example : Admissible.noLateWriter [writePair 0 1] ∧ Admissible.noLateWriter [writePair 1 0] := by
  decide

example : (checker ℕ).run [wr1 0 0, wr1 1 1] = (checker ℕ).run [wr1 1 1, wr1 0 0] := by
  decide +kernel
example : (checker ℕ).run [writeThree 0 1] = (checker ℕ).run [writeThree 1 0] := by
  decide +kernel
example : (checker ℕ).run [writePair 0 1] ≠ (checker ℕ).run [writePair 1 0] := by decide +kernel
example : (checker ℕ).run [wr1 0 0, wr1 1 1] = (checker ℕ).run [wr1 1 1, wr1 0 0] ∧
    (checker ℕ).run [writeThree 0 1] = (checker ℕ).run [writeThree 1 0] := by decide

example : (checker ℕ).run (orderedUpdate 0) ≠ (checker ℕ).run (orderedUpdate 1) := by
  decide +kernel
example : Admissible.noLateWriter (orderedUpdate 0 ++ [rd1 1 0]) ∧
    chain (orderedUpdate 0 ++ [rd1 1 0]) = true := by decide +kernel
example : Admissible.noLateWriter (orderedUpdate 1 ++ [rd1 1 0]) ∧
    chain (orderedUpdate 1 ++ [rd1 1 0]) = false := by decide +kernel

/-! ### Two chains -/

/-- Sessions 2 and 3 see two chains in different orders. -/
def crossedChains : List (Arrival Unit ℕ) :=
  [wr1 0 1, wr1 1 2, rd1 2 1, rd1 2 2, rd1 3 2, rd1 3 1]

#guard decide (Admissible.noLateWriter crossedChains)
#guard !chain crossedChains
#guard verdicts crossedChains = [true, true, false, false, false, false]
#guard chain crossedChains.dropLast
#guard verdicts crossedChains.dropLast = [true, true, true, true, true, true]

example : chain crossedChains = false := by decide +kernel
example : ((checker ℕ).run crossedChains.dropLast : Option (Core ℕ)).map
    (fun c => c.before 1 2 && c.link 2 3 1 3 && c.join 3 3 1 3) = some true := by
  decide +kernel

/-! ### A read of a value without a writer has no effect -/

#guard decide (Admissible.noLateWriter [wr1 0 1, rd1 1 7, rd2 1 7 1])
#guard !decide (Admissible.writerFirst [wr1 0 1, rd1 1 7, rd2 1 7 1])
#guard chain [wr1 0 1, rd1 1 7, rd2 1 7 1]
#guard verdicts [wr1 0 1, rd1 1 7, rd2 1 7 1] = [true, true, true, true, true, true]

/-! ### Probes of the one-key checker -/

#guard chain [wr1 0 2, rd2 0 2 1]
#guard !chain [wr1 0 1, wr1 0 2, rd2 0 2 1]

/-- Session 1 reads version 1 and starts a chain. Session 2 reads this chain and version 2. -/
def chainProbe : List (Arrival Unit ℕ) := [rd1 1 1, wr1 1 3, rd1 2 3, rd1 2 2]

#guard !chain ([wr1 0 1, upd 0 1 2] ++ chainProbe)
#guard chain ([wr1 0 1, wr1 0 2] ++ chainProbe)
#guard agrees [[wr1 0 2, rd2 0 2 1], [wr1 0 1, wr1 0 2, rd2 0 2 1],
  [wr1 0 1, upd 0 1 2] ++ chainProbe, [wr1 0 1, wr1 0 2] ++ chainProbe]

/-! ### Lost update with one key separates SI and SER from CC and PC -/

/-- Two sessions read the first version and write a new version. -/
def lostUpdate1 : List (Arrival Unit ℕ) := Optimal.CC.OneKey.lostUpdate

#guard decide (Admissible.noLateWriter lostUpdate1)
#guard decide (Admissible.writerFirst lostUpdate1)
#guard verdicts lostUpdate1 = [true, true, true, true, false, false]
#guard !chain lostUpdate1
#guard chain lostUpdate1.dropLast

/-! ### Write skew with two keys separates SI from SER -/

#guard verdicts writeSkew.arrivals = [true, true, true, true, true, false]
#guard verdicts lostUpdate.arrivals = [true, true, true, true, false, false]

/-! ### Snapshot Isolation with no blind overwrite and bounded arrival staleness -/

/-- Test the promise and the verdict of the front checker at each prefix. -/
def frontAgrees (d : ℕ) (l : List (Arrival ℕ ℕ)) : Bool :=
  l.inits.all fun p => decide (Admissible.noBlindOverwrite p) && Staleness.isStale d p &&
    (SI.Front.checker ℕ ℕ d).verdictAfter p == Reference.search .si (ofTrace p)

/-- The two writers read the values that they replace. Each reader sees only one update. -/
def longForkUpdates : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 0, .write 1 0]⟩⟩, ⟨1, ⟨[.read 0 0, .write 0 1]⟩⟩,
    ⟨2, ⟨[.read 1 0, .write 1 1]⟩⟩, ⟨3, ⟨[.read 0 1, .read 1 0]⟩⟩,
    ⟨4, ⟨[.read 1 1, .read 0 0]⟩⟩]

/-- The first reader sees the old value of key 1 before its update arrives. -/
def earlyReader : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 0, .write 1 0]⟩⟩, ⟨1, ⟨[.read 0 0, .write 0 1]⟩⟩,
    ⟨3, ⟨[.read 0 1, .read 1 0]⟩⟩, ⟨2, ⟨[.read 1 0, .write 1 1]⟩⟩,
    ⟨4, ⟨[.read 1 1, .read 0 0]⟩⟩]

/-- Session 1 reads version 1. After a write, the lag of version 1 increases to 1.
The last read in session 1 uses the older version 0. -/
def shifted : List (Arrival ℕ ℕ) :=
  [⟨0, ⟨[.write 0 0]⟩⟩, ⟨0, ⟨[.read 0 0, .write 0 1]⟩⟩, ⟨1, ⟨[.read 0 1]⟩⟩,
    ⟨0, ⟨[.read 0 1, .write 0 2]⟩⟩, ⟨1, ⟨[.read 0 0]⟩⟩]

#guard frontAgrees 0 [⟨0, ⟨[.write 0 1]⟩⟩, ⟨1, ⟨[]⟩⟩]
#guard frontAgrees 1 shifted.dropLast
#guard frontAgrees 2 lostUpdate.arrivals
#guard frontAgrees 2 writeSkew.arrivals
#guard frontAgrees 2 longForkUpdates
#guard frontAgrees 2 earlyReader
#guard frontAgrees 3 shifted
#guard !(SI.Front.checker ℕ ℕ 2).verdictAfter longForkUpdates
#guard !(SI.Front.checker ℕ ℕ 2).verdictAfter earlyReader
#guard !(SI.Front.checker ℕ ℕ 3).verdictAfter shifted

#guard match SI.Front.encode 3 1 3 2 ((SI.Front.checker ℕ ℕ 3).run shifted.dropLast) with
  | none => false
  | some (window, front) => window (0, 1) == some 1 && front (.inl 1, 0) == some 1

/-! ### The order of two reads at Read Committed -/

/-- Session 0 reads values 0 and 1 after two writes. -/
def twoReadsAfter (x y : ℕ) : List (Arrival ℕ ℕ) :=
  Forget.twoWrites x y ++ [⟨0, ⟨[.read 0 0, .read 0 1]⟩⟩]

#guard Staleness.isStale 2 (twoReadsAfter 0 1)
#guard Staleness.isStale 2 (twoReadsAfter 1 0)
#guard Reference.search .rc (ofTrace (twoReadsAfter 0 1))
#guard !Reference.search .rc (ofTrace (twoReadsAfter 1 0))

/-! ### The decision procedures of the input conditions -/

#guard decide (Admissible.noBlindOverwrite writeSkew.arrivals)
#guard decide (Admissible.noBlindOverwrite lostUpdate.arrivals)
#guard decide (Admissible.resolvedUpdate lostUpdate.arrivals)
#guard decide (Admissible.noBlindOverwrite lostUpdate1)
#guard !decide (Admissible.noBlindOverwrite [wr1 0 1, wr1 1 2])
#guard !decide (Admissible.resolvedUpdate [wr1 0 1, wr1 1 2])
#guard !decide (Admissible.noBlindOverwrite [wr1 0 1, upd 1 7 2])
#guard !decide (Admissible.resolvedUpdate [wr1 0 1, upd 1 7 2])
#guard decide (Admissible.resolvedUpdate [wr1 0 1, rd1 1 7, upd 1 1 2])
#guard !decide (Admissible.noBlindOverwrite [wr1 0 1, rd1 1 7, upd 1 1 2])

end IsolationMonitoring.OptimalSI
