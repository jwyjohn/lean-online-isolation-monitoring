module

public import IsolationMonitoring.Monitoring.Staleness.Basic
public import IsolationMonitoring.Foundations.RestrictedClosure

/-!
# The checker for inputs with a staleness bound

This file defines an online checker that forgets transactions. The number of transactions and list
entries that the checker keeps has a bound. The bound depends on the staleness bound `d`, the number
of keys, and the number of sessions. It does not depend on the length of the input.

This is not a bound on the number of bits. The state contains transaction identifiers and values. An
identifier contains a position in a session, and it needs more bits when the session becomes longer.
A value also needs more bits when more values occur. The file `Limits.lean` proves that no fixed
number of bits is sufficient.

## The kept transactions

* The live transactions: the writers of the last `d` versions of each key, and the last transaction
  of each session. The parents of a new transaction are live: the writers that it reads from, and
  the last transaction of its session.
* The anchors: a live transaction `u` has at most one anchor for each session and each key `x`. Let
  the writers of `x` in the session that are `u` or an ancestor of `u` in `so ∪ wr` be given. The
  anchor is the last one of them. The last writer of a key in a session is an anchor of the last
  transaction of the session.

The checker keeps the transitive closure of the saturated relation on the kept transactions.

## Main definitions

* `Staleness.Version`, `Staleness.Anchor`, `Staleness.State`: the data of a state.
* `Staleness.State.live`, `Staleness.State.kept`: the live and the kept transactions of a state.
* `Staleness.trim d`: keep the first `d` versions of each key.
* `Staleness.sources`: the candidates for the source of an inferred edge, for one external read.
* `Staleness.newEdges`: the edges that the checker adds for one arrival.
* `Staleness.step I d`: the step for one arrival.
* `Staleness.staleChecker I d`: the online checker.

## An external read outside the staleness bound

An external read can return a value that is not one of the last `d` versions of its key. Then the
checker sets the flag `broken` and stops. It does not report a violation, because such a read can be
correct. The verdict is `false` only if the checker found a cycle.
-/

@[expose] public section

namespace IsolationMonitoring.Staleness

variable {κ ν : Type}

/-- A version of a key: the last write of the key by one transaction. -/
structure Version (κ ν : Type) where
  /-- The key. -/
  key : κ
  /-- The value. -/
  val : ν
  /-- The transaction that wrote the value. -/
  writer : TxnId
deriving DecidableEq, Repr

/--
An anchor of a live transaction `node`: the last writer of `key` in one session that is `node` or
an ancestor of `node`.
-/
structure Anchor (κ : Type) where
  /-- The live transaction. -/
  node : TxnId
  /-- The key. -/
  key : κ
  /-- The writer of the key. -/
  writer : TxnId
deriving DecidableEq, Repr

/-- The state of the checker. -/
structure State (κ ν : Type) where
  /-- The last `d` versions of each key, the newest version first. -/
  versions : List (Version κ ν)
  /-- The last transaction of each session. -/
  lasts : List TxnId
  /-- The anchors of the live transactions. -/
  anchors : List (Anchor κ)
  /-- The transitive closure of the saturated relation on the kept transactions. -/
  reach : FinRel TxnId
  /-- `true` if the checker found a cycle. -/
  violation : Bool
  /-- `true` if an external read did not return one of the last `d` versions of its key. -/
  broken : Bool
deriving DecidableEq, Repr

namespace State

/-- The state before the first arrival. -/
def init : State κ ν := ⟨[], [], [], [], false, false⟩

/-- The live transactions: the writers of the kept versions and the last transactions. -/
def live (σ : State κ ν) : List TxnId := σ.versions.map Version.writer ++ σ.lasts

/-- The kept transactions: the live transactions and their anchors. -/
def kept (σ : State κ ν) : List TxnId := σ.live ++ σ.anchors.map Anchor.writer

/-- The last transaction of session `s`. The list is empty if the session is empty. -/
def prev (σ : State κ ν) (s : ℕ) : List TxnId := σ.lasts.filter fun u => u.sid = s

end State

variable [DecidableEq κ]

/-- Keep the first versions of each key. The list `seen` contains the keys of the versions
before. -/
def trimAux (d : ℕ) : List κ → List (Version κ ν) → List (Version κ ν)
  | _, [] => []
  | seen, e :: L =>
    if seen.count e.key < d then e :: trimAux d (e.key :: seen) L else trimAux d seen L

/-- Keep the first `d` versions of each key. -/
def trim (d : ℕ) (L : List (Version κ ν)) : List (Version κ ν) := trimAux d [] L

/-- The versions that the transaction `T` with identifier `t` writes. -/
def newVersions (T : Txn κ ν) (t : TxnId) : List (Version κ ν) :=
  T.writeKeys.dedup.filterMap fun k => (T.lastWrite k).map fun v => ⟨k, v, t⟩

/-- The key of an external read and the writer of its value, if the state contains the version. -/
def lookup [DecidableEq ν] (V : List (Version κ ν)) (kv : κ × ν) : Option (κ × TxnId) :=
  (V.find? fun e => e.key = kv.1 ∧ e.val = kv.2).map fun e => (kv.1, e.writer)

/-- The identifier of the next transaction of session `s`. The list `prev` contains the last
transaction of the session. -/
def newId (s : ℕ) : List TxnId → TxnId
  | [] => ⟨s, 0⟩
  | u :: _ => ⟨s, u.idx + 1⟩

/--
The candidates for the source of an inferred edge, for one external read of key `x`. The edge ends
in the writer of the read. The list `rs` contains the external reads of the new transaction with
their writers, and the read has the index `j`. The list `prev` contains the last transaction of the
session.

Each candidate is a kept writer of `x` that satisfies the premise of the level `I`, for RC, RA, and
CC. A candidate can be the writer of the read. Then it gives no edge, and `newEdges` removes it.
-/
def sources (I : Level) (A : List (Anchor κ)) (prev : List TxnId) (rs : List (κ × TxnId)) (j : ℕ)
    (x : κ) : List TxnId :=
  match I with
  | .rc => ((rs.take j).map Prod.snd).filter fun w => ⟨w, x, w⟩ ∈ A
  | .ra => ((rs.map Prod.snd).filter fun w => ⟨w, x, w⟩ ∈ A) ++
      (A.filter fun e => e.node ∈ prev ∧ e.key = x ∧ e.writer.sid = e.node.sid).map Anchor.writer
  | _ => (A.filter fun e => e.node ∈ prev ++ rs.map Prod.snd ∧ e.key = x).map Anchor.writer

/--
The edges that the checker adds for the new transaction `t`. The first part contains an edge to `t`
from each writer in `rs` and from the last transaction of the session. The second part contains the
inferred edges. For each external read, each candidate in `sources` that is not the writer of the
read gives an edge to this writer.
-/
def newEdges (I : Level) (A : List (Anchor κ)) (prev : List TxnId) (rs : List (κ × TxnId))
    (t : TxnId) : List (TxnId × TxnId) :=
  (prev ++ rs.map Prod.snd).map (fun p => (p, t)) ++
    rs.zipIdx.flatMap fun r =>
      ((sources I A prev rs r.2 r.1.1).filter (· ≠ r.1.2)).map fun t₂ => (t₂, r.1.2)

/-- The writers that can be an anchor of the new transaction `t`: `t` and the anchors of its
parents. -/
def candidates (T : Txn κ ν) (A : List (Anchor κ)) (parents : List TxnId) (t : TxnId) :
    List (Anchor κ) :=
  (T.writeKeys.map fun x => ⟨t, x, t⟩) ++
    (A.filter fun e => e.node ∈ parents).map fun e => ⟨t, e.key, e.writer⟩

/-- For each session and each key, keep the candidate that is the last in the session. -/
def newAnchors (C : List (Anchor κ)) : List (Anchor κ) :=
  (C.filter fun e => ∀ e' ∈ C, e'.key = e.key → e'.writer.sid = e.writer.sid →
    e'.writer.idx ≤ e.writer.idx).dedup

/-- The state after the new transaction `T` of session `s`. The list `rs` contains the external
reads of `T` with their writers. -/
def update (I : Level) (d : ℕ) (σ : State κ ν) (s : ℕ) (T : Txn κ ν) (rs : List (κ × TxnId)) :
    State κ ν :=
  let prev := σ.prev s
  let t := newId s prev
  let versions := trim d (newVersions T t ++ σ.versions)
  let lasts := t :: σ.lasts.filter fun u => u.sid ≠ s
  let live := versions.map Version.writer ++ lasts
  let anchors := newAnchors (candidates T σ.anchors (prev ++ rs.map Prod.snd) t) ++
    σ.anchors.filter fun e => e.node ∈ live
  let kept := (live ++ anchors.map Anchor.writer).dedup
  let c := FinRel.addEdges (σ.reach, σ.violation) (newEdges I σ.anchors prev rs t)
  { versions := versions
    lasts := lasts
    anchors := anchors
    reach := (kept ×ˢ kept).filter fun p => p ∈ c.1
    violation := c.2
    broken := false }

/--
The step for one arrival. If the flag `broken` is `true`, the state does not change. If an external
read does not return a kept version, the flag becomes `true`.
-/
def step [DecidableEq ν] (I : Level) (d : ℕ) (σ : State κ ν) (a : Arrival κ ν) : State κ ν :=
  if σ.broken then σ
  else if a.txn.extReads.all fun kv => (lookup σ.versions kv).isSome then
    update I d σ a.sid a.txn (a.txn.extReads.filterMap (lookup σ.versions))
  else { σ with broken := true }

/-- The online checker for inputs with arrival staleness `d`, for the levels RC, RA, and CC. -/
def staleChecker [DecidableEq ν] (I : Level) (d : ℕ) : OnlineChecker κ ν where
  State := State κ ν
  init := State.init
  step := step I d
  verdict σ := !σ.violation

end IsolationMonitoring.Staleness
