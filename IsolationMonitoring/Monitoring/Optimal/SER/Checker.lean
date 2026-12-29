module

public import IsolationMonitoring.Checker.Online

/-!
# A port checker for Serializability

The checker uses the promise `resolvedUpdate`, which includes `noBlindOverwrite`.
With blind overwrites the check needs a search for a commit order.

The ports are the endpoints of possible edges to and from the next arrival.
The target for version `x` is the child of its writer. Thus an external read of `x`
selects the row for its outgoing edge directly. A missing child gives an empty row.
`Src` gives the sources of incoming edges.

`Core.reach x (.ver y)` gives the strict version order for versions of one key.
The other columns record paths to sessions and to readers of current versions.
`Core.step` tests for a fork and for a cycle through the arrival.
`serChecker` keeps the state `none` after a violation.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER

/-- A key and the value of a last write of that key. -/
abbrev Version := ℕ × ℕ

/-- A session, a writer, or the writer and readers of a current version. -/
inductive Src where
  | sess (s : ℕ)
  | ver (x : Version)
  | rg (x : Version)
deriving DecidableEq, Repr

/-- A state without a violation. A path can have length zero. -/
@[ext] structure Core where
  /-- The versions with writers. -/
  known : Version → Bool
  /-- The versions with children. -/
  closed : Version → Bool
  /-- Paths from children to sources. -/
  reach : Version → Src → Bool

namespace Core

/-- The state for the empty input. -/
def empty : Core := ⟨fun _ => false, fun _ => false, fun _ _ => false⟩

/-- The arrival is a new child for version `x`. -/
def child (c : Core) (a : Arrival ℕ ℕ) (x : Version) : Bool :=
  c.known x && decide (x ∈ a.txn.extReads) && decide (a.txn.Writes x.1)

/-- The arrival reads a version with a child and writes the same key. -/
def fork (c : Core) (a : Arrival ℕ ℕ) : Bool :=
  a.txn.extReads.any fun x => c.closed x && decide (a.txn.Writes x.1)

/-- An old target reaches an incoming edge of the arrival. -/
def intoNew (c : Core) (a : Arrival ℕ ℕ) (t : Version) : Bool :=
  c.reach t (.sess a.sid) || a.txn.extReads.any fun x =>
    c.reach t (.ver x) || (decide (a.txn.Writes x.1) && c.reach t (.rg x))

/-- An outgoing edge of the arrival leads to an old source. -/
def fromNew (c : Core) (a : Arrival ℕ ℕ) (q : Src) : Bool :=
  a.txn.extReads.any fun t => c.reach t q

/-- An outgoing edge leads back to an incoming edge. -/
def cycle (c : Core) (a : Arrival ℕ ℕ) : Bool :=
  a.txn.extReads.any (c.intoNew a)

/-- A group of readers ceases to be a source when the version gets a child. -/
def keep (c : Core) (a : Arrival ℕ ℕ) : Src → Bool
  | .rg x => !(c.closed x || c.child a x)
  | _ => true

/-- The arrival belongs to this source if the source stays active. -/
def joins (c : Core) (a : Arrival ℕ ℕ) : Src → Bool
  | .sess s => decide (a.sid = s)
  | .ver x => decide (a.txn.lastWrite x.1 = some x.2)
  | .rg x => decide (a.txn.lastWrite x.1 = some x.2) ||
      (c.known x && decide (x ∈ a.txn.extReads))

/-- Add the versions and the paths through the arrival. -/
def add (c : Core) (a : Arrival ℕ ℕ) : Core where
  known x := c.known x || decide (a.txn.lastWrite x.1 = some x.2)
  closed x := c.closed x || c.child a x
  reach t q := c.keep a q && (c.reach t q ||
    ((c.child a t || c.intoNew a t) && (c.joins a q || c.fromNew a q)))

/-- Reject a fork or a cycle. Otherwise add the arrival. -/
def step (c : Core) (a : Arrival ℕ ℕ) : Option Core :=
  if c.fork a || c.cycle a then none else some (c.add a)

end Core

/-- The online SER checker on `resolvedUpdate` and `noBlindOverwrite`. -/
def serChecker : OnlineChecker ℕ ℕ where
  State := Option Core
  init := some Core.empty
  step o a := o.bind fun c => c.step a
  verdict o := o.isSome

variable {l : List (Arrival ℕ ℕ)} {c : Core}

theorem run_concat_of_some (hr : serChecker.run l = some c) (a : Arrival ℕ ℕ) :
    serChecker.run (l ++ [a]) = c.step a := by
  rw [OnlineChecker.run_concat, hr]
  rfl

theorem run_concat_of_none (hr : serChecker.run l = none) (a : Arrival ℕ ℕ) :
    serChecker.run (l ++ [a]) = none := by
  rw [OnlineChecker.run_concat, hr]
  rfl

end IsolationMonitoring.Optimal.SER
