module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontEdges

/-!
# The front checker for Snapshot Isolation

The input has no blind overwrite and has arrival staleness at most `d`.

* `Core.window` keeps the last `d` versions of each key in order, newest first.
* `Core.front` gives the smallest lag of a writer with a path to each role. It suffices
  to keep lags `i` with `i + 2 ≤ d`. A later stale read can reach this writer by an
  anti-dependency only if its parent is still in the window.
* `Core.fork` tests if an arrival updates an old version with a child.
* `Core.cycle` tests if such a child reaches a predecessor of the arrival.
* `Core.update` updates the window and the minimum lags.
* `checker` is the online checker. A violation gives the state `none`.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

variable {κ ν : Type}

/-- The latest values and the minimum lags for paths to the roles. -/
structure Core (κ ν : Type) where
  /-- The values of the last versions, newest first. -/
  window : κ → List ν
  /-- The smallest lag of a source with a path to the given role. -/
  front : Role κ → κ → Option ℕ

/-- The version roles have a lag below the size of the window. -/
def Role.valid (d : ℕ) : Role κ → Bool
  | .version _ j => decide (j < d)
  | _ => true

/-- The new node has the session role of the arrival and one version role per written key. -/
def Role.isNew [DecidableEq κ] (a : Arrival κ ν) : Role κ → Bool
  | .last s => decide (s = a.sid)
  | .version k i => decide (a.txn.Writes k ∧ i = 0)
  | .readers _ => false

namespace Core

/-- Before the first arrival, the windows and the fronts are empty. -/
def empty : Core κ ν := ⟨fun _ => [], fun _ _ => none⟩

/-- The writer at lag `i` reaches the role if the minimum lag is at most `i`. -/
def covers (σ : Core κ ν) (r : Role κ) (k : κ) (i : ℕ) : Bool :=
  match σ.front r k with
  | none => false
  | some j => decide (j ≤ i)

variable [DecidableEq κ] [DecidableEq ν]

/-- Each key and lag that the arrival reads. -/
def reads (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) : List (κ × ℕ) :=
  ((a.txn.extReads ×ˢ List.range d).filter fun p =>
    decide ((σ.window p.1.1)[p.2]? = some p.1.2)).map fun p => (p.1.1, p.2)

/-- The keys and lags of the children of the stale versions that the arrival reads. -/
def children (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) : List (κ × ℕ) :=
  (σ.reads d a).filterMap fun (k, i) =>
    match i with
    | 0 => none
    | j + 1 => some (k, j)

/-- The arrival writes a key and reads a stale version of it. -/
def fork (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) : Bool :=
  (σ.children d a).any fun p => decide (a.txn.Writes p.1)

/-- A path reaches a predecessor by session order or by a write-read edge. -/
def direct (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) (k : κ) (i : ℕ) : Bool :=
  σ.covers (.last a.sid) k i ||
    (σ.reads d a).any fun p => σ.covers (.version p.1 p.2) k i

/-- A path reaches the new transaction, possibly through the readers of an updated key. -/
def incoming (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) (k : κ) (i : ℕ) : Bool :=
  σ.direct d a k i || a.txn.writeKeys.any fun u => σ.covers (.readers u) k i

/-- A child of a stale version reaches a predecessor of the arrival. -/
def cycle (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) : Bool :=
  (σ.children d a).any fun p => σ.direct d a p.1 p.2

/-- A path to an old role can also use an edge from a predecessor to a child. -/
def inherited (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) (k : κ) (i : ℕ) (r : Role κ) : Bool :=
  σ.covers r k i || (σ.direct d a k i &&
    (σ.children d a).any fun p => σ.covers r p.1 p.2)

/-- The paths from an old source to the new roles. The source still has its old lag. -/
def fromOld (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) (k : κ) (i : ℕ) : Role κ → Bool
  | .last s =>
    if s = a.sid then σ.incoming d a k i else σ.inherited d a k i (.last s)
  | .version u j =>
    if a.txn.Writes u then
      match j with
      | 0 => σ.incoming d a k i
      | j + 1 => σ.inherited d a k i (.version u j)
    else σ.inherited d a k i (.version u j)
  | .readers u =>
    if a.txn.Writes u then false
    else σ.inherited d a k i (.readers u) ||
      (decide ((u, 0) ∈ σ.reads d a) && σ.direct d a k i)

/-- The paths after the lags of the sources change. -/
def path (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) (r : Role κ) (k : κ) (i : ℕ) : Bool :=
  if a.txn.Writes k then
    match i with
    | 0 => r.isNew a
    | j + 1 => σ.fromOld d a k j r
  else σ.fromOld d a k i r

/-- The new window for one key. -/
def nextWindow (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) (k : κ) : List ν :=
  ((a.txn.lastWrite k).toList ++ σ.window k).take d

/-- Compute the new window and the minimum lags. Each search has fewer than `d` candidates
when `d` is positive. -/
def update (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) : Core κ ν where
  window := σ.nextWindow d a
  front r k := if r.valid d then
      (List.range (d - 1)).find? fun i =>
        decide (i < (σ.nextWindow d a k).length) && σ.path d a r k i
    else none

/-- A fork or a cycle gives a violation. -/
def step (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) : Option (Core κ ν) :=
  if σ.fork d a || σ.cycle d a then none else some (σ.update d a)

end Core

/-- The front checker for Snapshot Isolation with no blind overwrite and arrival
staleness `d`. -/
def checker (κ ν : Type) [DecidableEq κ] [DecidableEq ν] (d : ℕ) : OnlineChecker κ ν where
  State := Option (Core κ ν)
  init := some Core.empty
  step o a := o.bind fun σ => σ.step d a
  verdict o := o.isSome

end IsolationMonitoring.SI.Front
