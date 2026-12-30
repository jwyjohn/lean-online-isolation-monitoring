module

public import IsolationMonitoring.Checker.Online
public import Mathlib.Data.Finmap
public import Mathlib.Data.Finset.Prod

/-!
# The one-key checker for Snapshot Isolation and Serializability

This file defines an online checker for Snapshot Isolation and Serializability with one key.
`ChainLevel` proves that the two levels give the same verdict. `ChainCorrect` proves correctness
on `Admissible.noLateWriter`. `ChainExact` proves that lost update separates both levels from
Causal Consistency.

In a successful step, a transaction that reads a version and writes the key gives the next
version of a chain. A transaction that writes the key and reads no version starts a new chain.
The root of a chain is its first version.
The checker keeps the chains, a strict partial order on them and a current entry for each
session that read or wrote a version. Three finite maps store the version entries, the last
index of each chain and the session entries. A finite set stores the pairs of the order.
`Core.ext` shows that the four queries determine all the data. The query equations for
`moved`, `newRoot` and `newChild` describe the changes to the four tables.

## Main definitions

* `Core ν` contains the data of a state without a violation.
  * `ver v`: the entry of the version `v`. The entry `(r, d)` means that `v` is the version with
    index `d` of the chain whose first version is `r`.
  * `len r`: the number of versions of the chain with the first version `r`.
  * `before r r'`: the chain of `r` precedes the chain of `r'` in the stored order.
  * `cur s`: the entry of the last version that a transaction of session `s` read or wrote.
* `Core.lt σ x y` compares entries `x` and `y` by chain index or the stored order.
* `Core.linkPairs σ m t` extends `before` with the new pair `(m, t)` and the pairs that
  follow from it. `Core.link` tests membership.
* `Core.blocked σ s y` tests if the version with entry `y` precedes the version of session `s`.
* `Core.joinPairs σ s r` puts the root of session `s` before `r` if they differ.
  Otherwise it keeps `before`. `Core.join` tests membership.
* `Core.move σ s y` moves session `s` to the entry `y`. The result is `none` if the
  version of `y` is before the version of the session.
* `Core.newRoot` starts a chain. `Core.newChild` adds a version to the end of a chain.
* `Core.step σ a` gives the state after arrival `a`. The result is `none` for a violation.
* `Optimal.SI.OneKey.checker ν` is the online checker. Its state is `Option (Core ν)`.

The step ignores an external read of a value that is not a version. On inputs without a late
writer, such a read has no writer in the input.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SI.OneKey

variable {ν : Type}

/-- The data of a state of the one-key checker without a violation. -/
structure Core (ν : Type) where
  /-- Each version maps to the first version of its chain and its index in the chain. -/
  versions : Finmap (fun _ : ν => ν × ℕ)
  /-- The first version of each chain maps to its last index. -/
  ends : Finmap (fun _ : ν => ℕ)
  /-- The pairs of first versions in the strict order of the chains. -/
  pairs : Finset (ν × ν)
  /-- Each session with a current version maps to its entry. -/
  sessions : Finmap (fun _ : ℕ => ν × ℕ)

/-- Compare the versions, chain ends, pairs and session maps of two states. -/
instance instDecidableEqCore [DecidableEq ν] : DecidableEq (Core ν)
  | ⟨v, e, p, s⟩, ⟨w, f, q, t⟩ =>
    decidable_of_iff (v = w ∧ e = f ∧ p = q ∧ s = t) (by simp only [Core.mk.injEq])

namespace Core

/-- The state before the first arrival. -/
def empty : Core ν := ⟨∅, ∅, ∅, ∅⟩

/-- The entry of the current version of session `s`, if it has one. -/
def cur (σ : Core ν) (s : ℕ) : Option (ν × ℕ) := σ.sessions.lookup s

variable [DecidableEq ν]

/-- The entry of version `v`, if the checker has seen its writer. -/
def ver (σ : Core ν) (v : ν) : Option (ν × ℕ) := σ.versions.lookup v

/-- The length of the chain that starts at `r`. A missing entry gives length zero. -/
def len (σ : Core ν) (r : ν) : ℕ := ((σ.ends.lookup r).map Nat.succ).getD 0

/-- The chain that starts at `p` precedes the chain that starts at `q`. -/
def before (σ : Core ν) (p q : ν) : Bool := decide ((p, q) ∈ σ.pairs)

/-- Equal answers to all four queries give equal states. -/
@[ext] theorem ext {σ τ : Core ν} (hv : σ.ver = τ.ver) (hl : σ.len = τ.len)
    (hb : σ.before = τ.before) (hc : σ.cur = τ.cur) : σ = τ := by
  have ev : σ.versions = τ.versions := Finmap.ext_lookup fun v => congrFun hv v
  have el : σ.ends = τ.ends := by
    apply Finmap.ext_lookup
    intro r
    have e := congrFun hl r
    unfold len at e
    cases hs : σ.ends.lookup r <;> cases ht : τ.ends.lookup r <;> simp [hs, ht] at e ⊢
    exact e
  have eb : σ.pairs = τ.pairs := by
    apply Finset.ext
    rintro ⟨p, q⟩
    simpa only [before, decide_eq_true_eq] using Bool.eq_iff_iff.mp (congrFun (congrFun hb p) q)
  have ec : σ.sessions = τ.sessions := Finmap.ext_lookup fun s => congrFun hc s
  cases σ
  cases τ
  exact (Core.mk.injEq ..).mpr ⟨ev, el, eb, ec⟩

/-- The version with entry `x` has a smaller index in the same chain as `y`, or its chain
precedes the chain of `y` in the stored order. -/
def lt (σ : Core ν) (x y : ν × ℕ) : Bool :=
  if x.1 = y.1 then decide (x.2 < y.2) else σ.before x.1 y.1

/-- Add all pairs from `m` and its predecessors to `t` and its successors. -/
def linkPairs (σ : Core ν) (m t : ν) : Finset (ν × ν) :=
  let xs := insert m ((σ.pairs.filter fun p => p.2 = m).image Prod.fst)
  let ys := insert t ((σ.pairs.filter fun p => p.1 = t).image Prod.snd)
  σ.pairs ∪ (xs ×ˢ ys)

/-- Test the order after the addition of `(m, t)` and the pairs that follow by transitivity. -/
def link (σ : Core ν) (m t : ν) (x y : ν) : Bool :=
  decide ((x, y) ∈ σ.linkPairs m t)

/-- The version with entry `y` is before the version of the session `s`. -/
def blocked (σ : Core ν) (s : ℕ) (y : ν × ℕ) : Bool :=
  match σ.cur s with
  | none => false
  | some x => σ.lt y x

/-- If session `s` has a current entry with a root other than `r`, put that root before `r`.
Otherwise keep the order `before`. -/
def joinPairs (σ : Core ν) (s : ℕ) (r : ν) : Finset (ν × ν) :=
  match σ.cur s with
  | none => σ.pairs
  | some x => if x.1 = r then σ.pairs else σ.linkPairs x.1 r

/-- Test the order after session `s` moves to the chain of `r`. -/
def join (σ : Core ν) (s : ℕ) (r p q : ν) : Bool :=
  decide ((p, q) ∈ σ.joinPairs s r)

/-- Update the order and the session entry for a move to `y`. -/
def moved (σ : Core ν) (s : ℕ) (y : ν × ℕ) : Core ν :=
  { σ with pairs := σ.joinPairs s y.1, sessions := σ.sessions.insert s y }

/--
The session `s` moves to the entry `y`. The result is `none` if the version of `y` is before the
version of the session. If the two versions are in different chains, the chain of the session
becomes a chain before the chain of `y`.
-/
def move (σ : Core ν) (s : ℕ) (y : ν × ℕ) : Option (Core ν) :=
  if σ.blocked s y then none else some (σ.moved s y)

/-- Start a chain for the new version `c` in session `s`. If the session has a current
version, put its chain before the new one. -/
def newRoot (σ : Core ν) (s : ℕ) (c : ν) : Core ν where
  versions := σ.versions.insert c (c, 0)
  ends := σ.ends.insert c 0
  pairs := σ.joinPairs s c
  sessions := σ.sessions.insert s (c, 0)

/-- The state with the new version `c` after the version with entry `y`, written in
session `s`. -/
def newChild (σ : Core ν) (s : ℕ) (y : ν × ℕ) (c : ν) : Core ν where
  versions := σ.versions.insert c (y.1, y.2 + 1)
  ends := σ.ends.insert y.1 (y.2 + 1)
  pairs := σ.pairs
  sessions := σ.sessions.insert s (y.1, y.2 + 1)

/-- Insertion changes the answer to a query only at the given key. -/
private theorem query_insert {α β γ : Type} [DecidableEq α]
    (f : Option β → γ) (t : Finmap fun _ : α => β) (k : α) (v : β) :
    (fun a => f ((t.insert k v).lookup a)) =
      Function.update (fun a => f (t.lookup a)) k (f (some v)) := by
  funext a
  by_cases h : a = k
  · subst a
    rw [Finmap.lookup_insert, Function.update_self]
  · rw [Finmap.lookup_insert_of_ne _ h, Function.update_of_ne h]

/-! ### Query equations for the three changes of state -/

variable (σ : Core ν) (s : ℕ) (y : ν × ℕ) (c : ν)

/-- A move preserves all version entries. -/
@[simp] theorem ver_moved : (σ.moved s y).ver = σ.ver := rfl

/-- A move preserves all chain lengths. -/
@[simp] theorem len_moved : (σ.moved s y).len = σ.len := rfl

/-- A move to `y` gives the order from `join` with its root. -/
@[simp] theorem before_moved : (σ.moved s y).before = σ.join s y.1 := rfl

/-- A move gives session `s` the entry `y` and preserves the other session entries. -/
@[simp] theorem cur_moved : (σ.moved s y).cur = Function.update σ.cur s (some y) :=
  query_insert id σ.sessions s y

/-- A new root has index zero. The other version entries stay the same. -/
@[simp] theorem ver_newRoot :
    (σ.newRoot s c).ver = Function.update σ.ver c (some (c, 0)) :=
  query_insert id σ.versions c (c, 0)

/-- A new chain has length one. The other lengths stay the same. -/
@[simp] theorem len_newRoot : (σ.newRoot s c).len = Function.update σ.len c 1 :=
  query_insert (fun i => (i.map Nat.succ).getD 0) σ.ends c 0

/-- A new chain gives the order from `join` with the new root. -/
@[simp] theorem before_newRoot : (σ.newRoot s c).before = σ.join s c := rfl

/-- Only the writing session receives the new root entry. -/
@[simp] theorem cur_newRoot :
    (σ.newRoot s c).cur = Function.update σ.cur s (some (c, 0)) :=
  query_insert id σ.sessions s (c, 0)

/-- The child takes the next index after `y`. The other version entries stay the same. -/
@[simp] theorem ver_newChild :
    (σ.newChild s y c).ver = Function.update σ.ver c (some (y.1, y.2 + 1)) :=
  query_insert id σ.versions c (y.1, y.2 + 1)

/-- Only the chain of `y` gets a new length, two more than the index of `y`. -/
@[simp] theorem len_newChild :
    (σ.newChild s y c).len = Function.update σ.len y.1 (y.2 + 2) :=
  query_insert (fun i => (i.map Nat.succ).getD 0) σ.ends y.1 (y.2 + 1)

/-- The addition of a child preserves the chain order. -/
@[simp] theorem before_newChild : (σ.newChild s y c).before = σ.before := rfl

/-- Only the writing session receives the child entry. -/
@[simp] theorem cur_newChild :
    (σ.newChild s y c).cur = Function.update σ.cur s (some (y.1, y.2 + 1)) :=
  query_insert id σ.sessions s (y.1, y.2 + 1)

/-- The entries of the external reads of an arrival whose values are versions. -/
def readEntries (σ : Core ν) (a : Arrival Unit ν) : List (ν × ℕ) :=
  a.txn.extReads.filterMap fun kv => σ.ver kv.2

/--
The state after the arrival `a`. The result is `none` in three cases: the arrival reads two
different versions, the session cannot move to the version that the arrival reads, or the
arrival writes the key and the version that it reads has a next version.
-/
def step (σ : Core ν) (a : Arrival Unit ν) : Option (Core ν) :=
  match σ.readEntries a, a.txn.lastWrite () with
  | [], none => some σ
  | [], some c => some (σ.newRoot a.sid c)
  | y :: ys, w =>
    if ys.all fun z => decide (z = y) then
      (σ.move a.sid y).bind fun σ₁ =>
        match w with
        | none => some σ₁
        | some c => if y.2 + 1 < σ₁.len y.1 then none else some (σ₁.newChild a.sid y c)
    else none

end Core

/-- The one-key checker for SI and SER. The state `none` records a violation. -/
def checker (ν : Type) [DecidableEq ν] : OnlineChecker Unit ν where
  State := Option (Core ν)
  init := some Core.empty
  step o a := o.bind fun σ => σ.step a
  verdict o := o.isSome

/-- Compare the finite data of two states, including the violation state. -/
instance instDecidableEqStateUnitChainChecker (ν : Type) [DecidableEq ν] :
    DecidableEq (checker ν).State :=
  inferInstanceAs (DecidableEq (Option (Core ν)))

end IsolationMonitoring.Optimal.SI.OneKey
