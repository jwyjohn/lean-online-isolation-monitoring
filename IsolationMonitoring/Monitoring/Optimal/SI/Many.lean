module

public import IsolationMonitoring.Checker.Online
public import Mathlib.Data.Finset.Prod

/-!
# An online checker for Snapshot Isolation with many keys

`siChecker` monitors SI on `resolvedUpdate`, which includes `noBlindOverwrite`.
The checker assumes this promise. It uses the same graph tests on all inputs.
With a blind overwrite, it can accept a history that violates SI.

The state keeps versions and paths in the SI graph. Each row starts at the child of a
version. Each column ends at a session, a writer or a group. The group of a version
contains its writer and the direct predecessors of its readers in session or write-read
order. The checker removes this group when the version gets a child.

`Core.step` tests for a second child and for a cycle. In `Core.add`, paths to the
parents of the arrival can continue to old children of versions that the arrival reads.
Paths to the arrival itself can also use a group of an updated version.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SI.Many

/-- The key and value of a last write. -/
abbrev Version := ℕ × ℕ

/-- The possible endpoints of paths in a column. -/
inductive Port where
  | session (s : ℕ)
  | writer (x : Version)
  | group (x : Version)
deriving DecidableEq

/-- Keep a group until its version gets a child. -/
def Port.keep (closed : Finset Version) : Port → Bool
  | .group x => decide (x ∉ closed)
  | _ => true

/-- The finite data of an accepted input. -/
@[ext] structure Core where
  /-- All versions with a writer. -/
  known : Finset Version
  /-- Paths of length zero or more from children to ports. -/
  paths : Finset (Version × Port)
deriving DecidableEq

/-- The data that one step uses from an arrival. -/
structure Event where
  /-- The session index. -/
  sid : ℕ
  /-- External reads with a writer. -/
  reads : Finset Version
  /-- Versions that the arrival reads and updates. -/
  updates : Finset Version
  /-- New versions. -/
  writes : Finset Version

/-- Each written key contributes its last value. -/
def lastWrites (t : Txn ℕ ℕ) : Finset Version :=
  (t.writeKeys.dedup.filterMap fun k => (t.lastWrite k).map (k, ·)).toFinset

/-- Ignore external reads without a writer. -/
def Core.event (c : Core) (a : Arrival ℕ ℕ) : Event :=
  let r := a.txn.extReads.toFinset ∩ c.known
  ⟨a.sid, r, r.filter (fun x => a.txn.Writes x.1), lastWrites a.txn⟩

/-- The session and writers with a direct edge to the arrival. -/
def Event.parents (e : Event) : Finset Port :=
  insert (.session e.sid) (e.reads.image .writer)

/-- Assume the old state satisfies `Model`, the extended input is writer-first,
and the arrival creates no fork. These ports give all sources of SI graph
edges to the arrival. -/
def Event.incoming (e : Event) : Finset Port :=
  e.parents ∪ e.updates.image .group

/-- The ports that contain the arrival. -/
def Event.joins (e : Event) : Finset Port :=
  insert (.session e.sid) (e.writes.image .writer ∪ e.writes.image .group)

namespace Core

/-- The state for the empty input. -/
def empty : Core := ⟨∅, ∅⟩

/-- The nonempty rows. Each child reaches its own session. -/
def closed (c : Core) : Finset Version := c.paths.image Prod.fst

/-- Rows that reach at least one of the given ports. -/
def rows (c : Core) (qs : Finset Port) : Finset Version :=
  (c.paths.filter fun p => p.2 ∈ qs).image Prod.fst

/-- Ports that a child of a version in the given set reaches. -/
def columns (c : Core) (xs : Finset Version) : Finset Port :=
  (c.paths.filter fun p => p.1 ∈ xs).image Prod.snd

/-- The arrival gives a version a second child. -/
def fork (c : Core) (e : Event) : Bool :=
  decide (∃ x ∈ e.updates, x ∈ c.closed)

/-- A child of a version that the arrival reads reaches a parent of the arrival. -/
def cycle (c : Core) (e : Event) : Bool :=
  decide (∃ x ∈ e.reads, x ∈ c.rows e.parents)

/-- Add paths through the new edges between old transactions and paths to the arrival. -/
def add (c : Core) (e : Event) : Core :=
  let viaRead := c.rows e.parents ×ˢ (c.columns e.reads ∪ e.reads.image .group)
  let toArrival := (e.updates ∪ c.rows e.incoming) ×ˢ e.joins
  let done := c.closed ∪ e.updates
  ⟨c.known ∪ e.writes, (c.paths ∪ viaRead ∪ toArrival).filter fun p => p.2.keep done⟩

/-- Reject an arrival that gives a fork or a cycle. -/
def step (c : Core) (a : Arrival ℕ ℕ) : Option Core :=
  let e := c.event a
  if c.fork e || c.cycle e then none else some (c.add e)

end Core

/-- The SI checker for `resolvedUpdate` and `noBlindOverwrite`. A violation persists. -/
def siChecker : OnlineChecker ℕ ℕ where
  State := Option Core
  init := some Core.empty
  step o a := o.bind fun c => c.step a
  verdict o := o.isSome

/-- Compare accepted states by their known versions and paths. All rejections have state
`none`. -/
instance : DecidableEq siChecker.State := inferInstanceAs (DecidableEq (Option Core))

end IsolationMonitoring.Optimal.SI.Many
