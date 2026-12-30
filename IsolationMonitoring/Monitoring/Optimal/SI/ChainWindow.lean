module

public import IsolationMonitoring.Monitoring.Optimal.SI.Chain
public import IsolationMonitoring.Monitoring.Staleness.Basic

/-!
# A window restriction of the one-key chain checker

This file defines a state restriction for the one-key chain checker. It keeps the newest
versions in a window, the chain entries of these versions, the current entry of every session,
the lengths of the window chains and the order on the interface roots. `checker` runs the chain
step on the restricted state and restricts the result to the next window.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SI.ChainWindow

open History Staleness
open Optimal.SI.OneKey

variable {ν : Type} [DecidableEq ν]

/-- Keep version entries whose values occur in a window. -/
def tableVersions (W : List ν) (σ : Core ν) : Finmap (fun _ : ν => ν × ℕ) :=
  W.foldl (fun m v => (σ.ver v).elim m fun x => m.insert v x) ∅

/-- The roots of the versions in a window. -/
def windowRoots (σ : Core ν) (W : List ν) : List ν :=
  W.filterMap σ.ver |>.map Prod.fst |>.dedup

/-- The current entries of the selected sessions. -/
def currentEntries (σ : Core ν) (S : List ℕ) : List (ν × ℕ) :=
  S.filterMap σ.cur

/-- The roots used by a window and selected session entries. -/
def interfaceRoots (σ : Core ν) (W : List ν) (S : List ℕ) : List ν :=
  (windowRoots σ W ++ (currentEntries σ S).map Prod.fst).dedup

/-- Keep chain ends for the selected roots. -/
def tableEnds (rs : List ν) (σ : Core ν) : Finmap (fun _ : ν => ℕ) :=
  rs.foldl (fun m r => (σ.ends.lookup r).elim m fun i => m.insert r i) ∅

/-- Keep current entries for the selected sessions. -/
def tableSessions (S : List ℕ) (σ : Core ν) : Finmap (fun _ : ℕ => ν × ℕ) :=
  S.foldl (fun m s => (σ.cur s).elim m fun x => m.insert s x) ∅

/-- Restrict a chain state to the versions in `W` and the sessions in `S`. -/
def restrictCore (W : List ν) (S : List ℕ) (σ : Core ν) : Core ν :=
  let wr := windowRoots σ W
  let ir := interfaceRoots σ W S
  { versions := tableVersions W σ
    ends := tableEnds wr σ
    pairs := σ.pairs.filter fun p => p.1 ∈ ir ∧ p.2 ∈ ir
    sessions := tableSessions S σ }

/-- Restrict a chain state to the versions in `W` and the sessions in `S`. -/
def Core.restrict (W : List ν) (S : List ℕ) (σ : Core ν) : Core ν :=
  restrictCore W S σ

/-- The next newest-first window after one arrival. -/
def nextWindow (d : ℕ) (W : List ν) (a : Arrival Unit ν) : List ν :=
  ((a.txn.lastWrite ()).toList ++ W).take d

/-- The state of the chain checker with its version window. -/
structure State where
  sessions : List ℕ
  window : List ν
  core : Core ν
deriving DecidableEq

/-- The checker that runs the chain step on its restricted state. -/
def checker (d : ℕ) : OnlineChecker Unit ν where
  State := Option (State (ν := ν))
  init := some ⟨[], [], Core.empty⟩
  step o a := o.bind fun p =>
    let S := if a.sid ∈ p.sessions then p.sessions else a.sid :: p.sessions
    let W := nextWindow d p.window a
    (p.core.step a).map fun τ =>
      ⟨S, W, Core.restrict W S τ⟩
  verdict o := o.isSome

end IsolationMonitoring.Optimal.SI.ChainWindow
