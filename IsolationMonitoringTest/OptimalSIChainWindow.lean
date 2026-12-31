module

public import IsolationMonitoring
meta import IsolationMonitoring

/-!
# Checks for the window restriction of the one-key chain checker

The checks compare the window checker with the reference search on short one-key inputs.
They also check the state relation and the monitoring theorem.
-/

namespace IsolationMonitoring.OptimalSIChainWindow

open History Examples
open Optimal.SI.OneKey
open Optimal.SI.ChainWindow

def writeAt (s v : ℕ) : Arrival Unit ℕ := ⟨s, ⟨[.write () v]⟩⟩

def readAt (s v : ℕ) : Arrival Unit ℕ := ⟨s, ⟨[.read () v]⟩⟩

def updateAt (s r w : ℕ) : Arrival Unit ℕ :=
  ⟨s, ⟨[.read () r, .write () w]⟩⟩

def accepted : List (Arrival Unit ℕ) :=
  [writeAt 0 0, updateAt 0 0 1, writeAt 1 2, updateAt 1 2 3]

def blind : List (Arrival Unit ℕ) :=
  [writeAt 0 0, writeAt 1 1, updateAt 0 0 2]

def rejected : List (Arrival Unit ℕ) :=
  [writeAt 0 0, writeAt 1 1, updateAt 0 0 2, updateAt 1 0 3]

def secondNewest : List (Arrival Unit ℕ) :=
  [writeAt 0 0, writeAt 0 1, readAt 1 0]

def depthZeroAccepted : List (Arrival Unit ℕ) :=
  [writeAt 0 0, writeAt 1 1, writeAt 0 2]

def depthZeroRead : List (Arrival Unit ℕ) :=
  [writeAt 0 0, readAt 0 0]

def overLimitTwo : List (Arrival Unit ℕ) := [writeAt 0 2]

def overLimitThree : List (Arrival Unit ℕ) := [writeAt 0 3]

def longAccepted : List (Arrival Unit ℕ) :=
  [writeAt 0 0, updateAt 0 0 1, writeAt 0 2, updateAt 0 2 3,
    writeAt 0 4, updateAt 0 4 5, writeAt 0 6, updateAt 0 6 7,
    writeAt 0 8, updateAt 0 8 9, writeAt 0 10, updateAt 0 10 11]

def shortArrivals : List (Arrival Unit ℕ) :=
  [writeAt 0 0, writeAt 0 1, readAt 0 0, updateAt 0 0 1]

def shortInputs : List (List (Arrival Unit ℕ)) :=
  [] :: (shortArrivals.map (fun a => [a]) ++
    shortArrivals.flatMap fun a => shortArrivals.map (fun b => [a, b]))

def shortAgrees (d : ℕ) (I : Level) : Bool :=
  shortInputs.all fun l =>
    !(decide (Admissible.stale d l)) ||
      ((checker d).verdictAfter l == Reference.search I (ofTrace l))

#guard decide (Admissible.stale 2 accepted)
#guard decide (Admissible.stale 2 blind)
#guard decide (Admissible.stale 3 rejected)

#guard (checker 2).verdictAfter accepted
#guard (checker 2).verdictAfter blind
#guard !(checker 3).verdictAfter rejected
#guard Reference.search .ser (ofTrace accepted)
#guard Reference.search .ser (ofTrace blind)
#guard !(Reference.search .ser (ofTrace rejected))
#guard Reference.search .si (ofTrace accepted)
#guard Reference.search .si (ofTrace blind)
#guard !Reference.search .si (ofTrace rejected)
#guard decide (Admissible.stale 2 secondNewest)
#guard (checker 2).verdictAfter secondNewest
#guard Reference.search .si (ofTrace secondNewest)
#guard Reference.search .ser (ofTrace secondNewest)
#guard decide (
  Option.map (fun p => p.window) ((checker 2).run overLimitTwo) ≠
    Option.map (fun p => p.window) ((checker 2).run overLimitThree))
#guard (match describe 2 2 2 ((checker 2).run overLimitTwo),
    describe 2 2 2 ((checker 2).run overLimitThree) with
  | some x, some y =>
    (List.finRange 2).map x.1 == (List.finRange 2).map y.1 &&
      (List.finRange 2).map x.2.1 == (List.finRange 2).map y.2.1 &&
      (List.finRange 2).map x.2.2.1 == (List.finRange 2).map y.2.2.1 &&
      (List.finRange 2).map x.2.2.2.1 == (List.finRange 2).map y.2.2.2.1 &&
      (List.finRange 4).map x.2.2.2.2.1 == (List.finRange 4).map y.2.2.2.2.1 &&
      (List.finRange 4).map (fun i => (List.finRange 4).map (x.2.2.2.2.2 i)) ==
        (List.finRange 4).map (fun i => (List.finRange 4).map (y.2.2.2.2.2 i))
  | none, none => true
  | _, _ => false)
#guard decide (Admissible.stale 0 depthZeroAccepted)
#guard (checker 0).verdictAfter depthZeroAccepted
#guard !(decide (Admissible.stale 0 depthZeroRead))
#guard (checker 2).verdictAfter longAccepted
#guard decide (Option.map (fun p => p.window.length) ((checker 2).run longAccepted) = some 2)
#guard decide (Option.map (fun p => p.core.versions.keys.card)
  ((checker 2).run longAccepted) = some 2)
#guard decide (Option.map (fun p => p.core.ends.keys.card)
  ((checker 2).run longAccepted) = some 1)
#guard shortAgrees 0 .si
#guard shortAgrees 0 .ser
#guard shortAgrees 1 .si
#guard shortAgrees 1 .ser
#guard shortAgrees 2 .si
#guard shortAgrees 2 .ser
#guard bits 2 4 2 = 63
#guard bits 2 1024 2 = 175

example : (checker 2).verdictAfter accepted =
    Reference.search .ser (ofTrace accepted) := by decide +kernel

example : (checker 2).verdictAfter blind =
    Reference.search .ser (ofTrace blind) := by decide +kernel

example : (checker 3).verdictAfter rejected =
    Reference.search .ser (ofTrace rejected) := by decide +kernel

example : (checker 2).run accepted = expectedState 2 accepted :=
  IsolationMonitoring.Optimal.SI.ChainWindow.run_eq_restrict 2 accepted (by decide)

example : (checker (ν := ℕ) 2).Monitors .ser (Admissible.stale 2) :=
  IsolationMonitoring.Optimal.SI.ChainWindow.monitors (ν := ℕ) 2 (I := .ser) (by decide)

example : (checker 2).UsesBits (Within 2 4 2) (bits 2 4 2) :=
  IsolationMonitoring.Optimal.SI.ChainWindow.usesBits 2 4 2

end IsolationMonitoring.OptimalSIChainWindow
