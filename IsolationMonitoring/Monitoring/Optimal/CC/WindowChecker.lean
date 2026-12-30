module

public import IsolationMonitoring.Monitoring.Optimal.CC.ManyChecker
public import Mathlib.Data.Finset.Option

/-!
# A window checker for CC

For `2 ≤ d`, each successful run on an admissible input gives a `State` with two tables.
They store the last `d` versions of each key and paths in CC saturation.
Each row describes the frontier of a session or a version in the window. For each source
in the window, the row gives the keys of the versions that the source reaches in the
frontier. One more bit records a path to a different version of the source key.
The end of such a path can be outside the window.

`scan` tests external reads for cycles and adds paths through their inferred edges.
`State.push` adds the new writes and removes the sources and rows that leave the window.
`windowChecker` accepts all inputs for a staleness bound of zero or one.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open ManyKeys

/-- A version with its lag. The newest version of each key has lag zero. -/
abbrev Cell := Version × ℕ

/-- A row for a session or for a version in the window. -/
abbrev Index := ℕ ⊕ Version

/-- With tag `some k`, the source reaches a version of key `k`. With tag `none`, it reaches
a different version of its own key. -/
abbrev Mark := Version × Option ℕ

/-- Pairs of a row index and a path mark. -/
abbrev Table := Finset (Index × Mark)

/-- The window and the table after a successful run. -/
structure State where
  /-- The versions with lag below the window size. -/
  cells : Finset Cell
  /-- The path marks in each frontier. -/
  paths : Table

/-- Compare the two sets of cells and the two sets of path marks separately. -/
instance instDecidableEqState : DecidableEq State
  | ⟨c, p⟩, ⟨b, q⟩ => decidable_of_iff (c = b ∧ p = q) (by simp only [State.mk.injEq])

/-- The initial state. -/
def State.empty : State := ⟨∅, ∅⟩

/-- Increase the lag on written keys, add the new versions, and enforce the lag limit. -/
def slide (d : ℕ) (C : Finset Cell) (T : Txn ℕ ℕ) : Finset Cell :=
  let old := C.image fun p => (p.1, if T.Writes p.1.1 then p.2 + 1 else p.2)
  let new := T.writes.image fun x => (x, 0)
  (old ∪ new).filter fun p => p.2 < d

/-- All marks in one row. -/
def lookup (B : Table) (i : Index) : Finset Mark :=
  CC.Table.row B i

/-- The union of the rows of the session and the versions that the transaction reads. -/
def parents (B : Table) (s : ℕ) (rs : List Version) : Finset Mark :=
  lookup B (.inl s) ∪ rs.toFinset.biUnion fun x => lookup B (.inr x)

/-- The keys that the source reaches in one row. -/
def keys (F : Finset Mark) (x : Version) : Finset ℕ :=
  Finset.eraseNone (CC.Table.row F x)

/-- The marks for a path from `a` to a version of `k`. The flag tests for distinct versions. -/
def marks (a : Version) (k : ℕ) (distinct : Bool) : Finset Mark :=
  if k = a.1 ∧ distinct then {(a, some k), (a, none)} else {(a, some k)}

/-- Add paths from the sources in `A` through `x`. Each source gains the keys that `x` reaches
in each row. A new path cannot end at its source after the cycle test. -/
def spread (B : Table) (A : Finset Version) (x : Version) : Table :=
  B ∪ (B.image Prod.fst).biUnion fun i =>
    {i} ×ˢ A.biUnion fun a => (keys (lookup B i) x).biUnion fun k => marks a k true

/-- The sources that reach the parent frontier on the key of `x` and do not yet reach `x`. -/
def incoming (B : Table) (L : Finset Version) (P : Finset Mark) (x : Version) : Finset Version :=
  L.filter fun a => (a, some x.1) ∈ P ∧ (a, some x.1) ∉ lookup B (.inr x)

/-- Process the inferred edges for the remaining reads. Each test uses all parent rows. -/
def scan (L : Finset Version) (s : ℕ) (rs : List Version) (B : Table) :
    List Version → Option Table
  | [] => some B
  | x :: xs =>
    let P := parents B s rs
    if (x, none) ∈ P then none else scan L s rs (spread B (incoming B L P x) x) xs

/-- The new frontier contains the parents and the new writes. Each source that reaches a
parent reaches all new writes. Versions of the same new writer reach each other. -/
def written (P : Finset Mark) (W : Finset Version) : Finset Mark :=
  P ∪ (W ∪ P.image Prod.fst).biUnion fun a =>
    W.biUnion fun y => marks a y.1 (decide (y ≠ a))

/-- Keep every session row and each version row in the window. -/
def keep (L : Finset Version) : Index → Bool
  | .inl _ => true
  | .inr x => decide (x ∈ L)

/-- Replace the rows in `I` by `F`, then restrict both the rows and the sources. -/
def replaceRows (B : Table) (I : Finset Index) (F : Finset Mark) (L : Finset Version) : Table :=
  ((B.filter fun p => p.1 ∉ I) ∪ I ×ˢ F).filter fun p => keep L p.1 ∧ p.2.1 ∈ L

/-- The session of the arrival and each of its new versions get the same row. -/
def indices (s : ℕ) (W : Finset Version) : Finset Index :=
  insert (.inl s) (W.image (Sum.inr : Version → Index))

/-- Advance the window and give the new frontier to the session and the new versions. -/
def State.push (σ : State) (d : ℕ) (a : Arrival ℕ ℕ) (B : Table) : State :=
  let C := slide d σ.cells a.txn
  let W := a.txn.writes
  let F := written (parents B a.sid a.txn.extReads) W
  ⟨C, replaceRows B (indices a.sid W) F (C.image Prod.fst)⟩

/-- Test the reads before adding any writes of the arrival. -/
def State.step (σ : State) (d : ℕ) (a : Arrival ℕ ℕ) : Option State :=
  let rs := a.txn.extReads
  (scan (σ.cells.image Prod.fst) a.sid rs σ.paths rs).map (σ.push d a)

/-- The online checker for CC with arrival staleness at most `d`. A violation gives `none`. -/
def windowChecker (d : ℕ) : OnlineChecker ℕ ℕ where
  State := Option State
  init := some State.empty
  step o a := if d ≤ 1 then o else o.bind fun σ => σ.step d a
  verdict o := o.isSome

instance (d : ℕ) : DecidableEq (windowChecker d).State :=
  inferInstanceAs (DecidableEq (Option State))

end IsolationMonitoring.Optimal.CC.Window
