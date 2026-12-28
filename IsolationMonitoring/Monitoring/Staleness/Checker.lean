module

public import IsolationMonitoring.Monitoring.Staleness.Basic
public import IsolationMonitoring.Foundations.RestrictedClosure

/-!
# The checker for inputs with a staleness bound

This file defines an online checker that forgets transactions. The number of transactions and list
entries that the checker keeps has a bound. The bound depends on the staleness bound `d`, the number
of keys, and the number of sessions. It does not depend on the length of the input.

This is not a bound on the number of bits. The state contains transaction identifiers and values. If
the sets of possible identifiers and values grow, a code for these sets can need more bits. The file
`Limits.lean` gives a condition on the set of inputs. If the condition holds, no fixed number of
bits is sufficient for the states that the checker reaches.

## The kept transactions

* The live transactions: the writers of the last `d` versions of each key, and the last transaction
  of each session.
* The anchors: a live transaction `u` has at most one anchor for each session and each key `x`. Let
  the writers of `x` in the session that are `u` or an ancestor of `u` in `so ∪ wr` be given. The
  anchor is the last one of them. The last writer of a key in a session is an anchor of the last
  transaction of the session.

For a new transaction, the checker uses the writers of its external reads and the last transaction
of its session. These transactions are live, because the checker stops at an external read outside
the staleness bound. The predicate `Parent` in `Monitoring/GoodArrival.lean` also includes all
earlier transactions of the session. The checker can forget some of them.

Let the level be RC, RA, or CC, and let the input be differentiated and satisfy `Fresh d`. Then the
checker keeps the transitive closure of the saturated relation on the kept transactions.

## Main definitions

* `Staleness.Version`, `Staleness.Anchor`, `Staleness.State`: the data of a state.
* `Staleness.State.init`: the state before the first arrival.
* `Staleness.State.live`, `Staleness.State.kept`: the live and the kept transactions of a state.
* `Staleness.trim d`: keep the first `d` versions of each key.
* `Staleness.newVersions`, `Staleness.lookup`, `Staleness.newId`: the versions that a transaction
  writes, the writer for an external read, and the next identifier of a session.
* `Staleness.sources`: the candidates for the source of an inferred edge, for one external read.
* `Staleness.newEdges`: the edges that the checker adds for one arrival.
* `Staleness.candidates`, `Staleness.newAnchors`: the anchors of the new transaction.
* `Staleness.update I d`: the state after a new transaction whose external reads have a version in
  the state.
* `Staleness.step I d`: the step for one arrival.
* `Staleness.staleChecker I d`: the online checker.

## An external read outside the staleness bound

An external read can return a value that is not one of the last `d` versions of its key. Then the
checker sets the flag `broken` and stops. The read does not change the verdict, because such a read
can be correct. The verdict is `false` if and only if the checker found a cycle before.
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
an ancestor of `node`. The predicate `IsAnchor` gives the exact meaning.
-/
structure Anchor (κ : Type) where
  /-- The live transaction. -/
  node : TxnId
  /-- The key. -/
  key : κ
  /-- The writer of the key. -/
  writer : TxnId
deriving DecidableEq, Repr

/-- The state of the checker. Each field comment gives the purpose of the field. The structure `Inv`
and the theorem `versions_run` give the exact meaning and its conditions. -/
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

/-- The live transactions: the list of the writers of the kept versions, and then the list `lasts`.
An identifier can occur more than one time. -/
def live (σ : State κ ν) : List TxnId := σ.versions.map Version.writer ++ σ.lasts

/-- The kept transactions: the list `live`, and then the writers of the anchors. An identifier can
occur more than one time. -/
def kept (σ : State κ ν) : List TxnId := σ.live ++ σ.anchors.map Anchor.writer

/-- The members of `σ.lasts` in session `s`. If the invariant holds, the list contains only the last
transaction of the session, or it is empty if the session is empty. -/
def prev (σ : State κ ν) (s : ℕ) : List TxnId := σ.lasts.filter fun u => u.sid = s

end State

variable [DecidableEq κ]

/-- Keep the first versions of each key, at most `d` for each key. The list `seen` contains the keys
of the versions that the function kept before. These versions count for the number `d`. -/
def trimAux (d : ℕ) : List κ → List (Version κ ν) → List (Version κ ν)
  | _, [] => []
  | seen, e :: L =>
    if seen.count e.key < d then e :: trimAux d (e.key :: seen) L else trimAux d seen L

/-- Keep the first `d` versions of each key. -/
def trim (d : ℕ) (L : List (Version κ ν)) : List (Version κ ν) := trimAux d [] L

/-- The versions that the transaction `T` with identifier `t` writes. -/
def newVersions (T : Txn κ ν) (t : TxnId) : List (Version κ ν) :=
  T.writeKeys.dedup.filterMap fun k => (T.lastWrite k).map fun v => ⟨k, v, t⟩

/-- The key of an external read and the writer of its value. The writer comes from the first version
in the list `V` with this key and this value. If no such version exists, the result is `none`. -/
def lookup [DecidableEq ν] (V : List (Version κ ν)) (kv : κ × ν) : Option (κ × TxnId) :=
  (V.find? fun e => e.key = kv.1 ∧ e.val = kv.2).map fun e => (kv.1, e.writer)

/-- The identifier of the next transaction of session `s`. The list argument contains the last
transaction of the session, or it is empty if the session is empty. -/
def newId (s : ℕ) : List TxnId → TxnId
  | [] => ⟨s, 0⟩
  | u :: _ => ⟨s, u.idx + 1⟩

/--
The candidates for the source of an inferred edge, for one external read of key `x`. The edge ends
in the writer of the read. The list `rs` contains the external reads of the new transaction with
their writers, and the read has the index `j`. The list `prev` contains the last transaction of the
session.

The definition is for RC, RA, and CC. For each other level, it gives the candidates of CC. For RC,
RA, and CC, let the state satisfy the invariant. Then each candidate writes `x` and satisfies the
premise of the level, see `Inv.sources_sound`. A candidate can be the writer of the read. Then it
gives no edge, and `newEdges` removes it.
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

/--
The candidates for the anchors of the new transaction `t`. The first part contains `t` for each key
that it writes. The second part contains the writer of each anchor of a transaction in the list `P`.
The function `update` uses for `P` the last transaction of the session and the writers of the
external reads.
-/
def candidates (T : Txn κ ν) (A : List (Anchor κ)) (P : List TxnId) (t : TxnId) :
    List (Anchor κ) :=
  (T.writeKeys.map fun x => ⟨t, x, t⟩) ++
    (A.filter fun e => e.node ∈ P).map fun e => ⟨t, e.key, e.writer⟩

/-- For each session and each key, keep the candidate with the last writer in the session. The
result has no duplicate. -/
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
read does not return a version of the state, the flag becomes `true`, and the other data do not
change. In all other cases, the function `update` gives the new state.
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
