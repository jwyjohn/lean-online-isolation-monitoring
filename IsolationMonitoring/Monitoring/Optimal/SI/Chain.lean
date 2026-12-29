module

public import IsolationMonitoring.Checker.Online

/-!
# The chain checker for one key

This file defines an online checker for Snapshot Isolation and Serializability with one key.
`ChainLevel` proves that the two levels give the same verdict. `ChainCorrect` proves correctness
on `Admissible.noLateWriter`. `ChainExact` proves that lost update separates both levels from
Causal Consistency.

In a successful step, a transaction that reads a version and writes the key gives the next
version of a chain. A transaction that writes the key and reads no version starts a new chain.
The checker keeps the chains, a strict partial order on them and a current entry for each
session that read or wrote a version.

## Main definitions

* `Chain.Core ν`: the data of a state without a violation.
  * `ver v`: the entry of the version `v`. The entry `(r, d)` means that `v` is the version with
    index `d` of the chain whose first version is `r`.
  * `len r`: the number of versions of the chain with the first version `r`.
  * `before r r'`: the chain of `r` precedes the chain of `r'` in the stored order.
  * `cur s`: the entry of the last version that a transaction of session `s` read or wrote.
* `Chain.Core.lt σ x y`: the version with entry `x` precedes the version with entry `y`
  by chain index or the stored order.
* `Chain.Core.link σ m t`: the order `before` with the new pair `(m, t)` and the pairs that
  follow from it.
* `Chain.Core.blocked σ s y`: the version with entry `y` is before the version of the session
  `s`.
* `Chain.Core.join σ s r`: if session `s` has a different root, put that root before `r`.
  Otherwise keep `before`.
* `Chain.Core.move σ s y`: the session `s` moves to the entry `y`. The result is `none` if the
  version of `y` is before the version of the session.
* `Chain.Core.newRoot`, `Chain.Core.newChild`: the state with a new first version of a chain,
  and with a new last version of a chain.
* `Chain.Core.step σ a`: the state after the arrival `a`. The result is `none` for a violation.
* `Chain.chainChecker ν`: the online checker. Its state is `Option (Chain.Core ν)`.

The step ignores an external read of a value that is not a version. On inputs without a late
writer, such a read has no writer in the input.
-/

@[expose] public section

namespace IsolationMonitoring.Chain

variable {ν : Type}

/-- The data of a state of the chain checker without a violation. -/
structure Core (ν : Type) where
  /-- The entry of each version: the first version of its chain and its index in the chain. -/
  ver : ν → Option (ν × ℕ)
  /-- The number of versions of the chain with a given first version. -/
  len : ν → ℕ
  /-- A strict partial order on the first versions of the chains. -/
  before : ν → ν → Bool
  /-- The entry of the version of each session. -/
  cur : ℕ → Option (ν × ℕ)

namespace Core

/-- The state before the first arrival. -/
def empty : Core ν := ⟨fun _ => none, fun _ => 0, fun _ _ => false, fun _ => none⟩

variable [DecidableEq ν]

/-- The version with entry `x` has a smaller index in the same chain as `y`, or its chain
precedes the chain of `y` in the stored order. -/
def lt (σ : Core ν) (x y : ν × ℕ) : Bool :=
  if x.1 = y.1 then decide (x.2 < y.2) else σ.before x.1 y.1

/-- The order `before` with the new pair `(m, t)` and the pairs that follow from it by
transitivity. -/
def link (σ : Core ν) (m t : ν) (x y : ν) : Bool :=
  σ.before x y || ((decide (x = m) || σ.before x m) && (decide (y = t) || σ.before t y))

/-- The version with entry `y` is before the version of the session `s`. -/
def blocked (σ : Core ν) (s : ℕ) (y : ν × ℕ) : Bool :=
  match σ.cur s with
  | none => false
  | some x => σ.lt y x

/-- If session `s` has a current entry with a root other than `r`, put that root before `r`.
Otherwise keep the order `before`. -/
def join (σ : Core ν) (s : ℕ) (r : ν) : ν → ν → Bool :=
  match σ.cur s with
  | none => σ.before
  | some x => if x.1 = r then σ.before else σ.link x.1 r

/--
The session `s` moves to the entry `y`. The result is `none` if the version of `y` is before the
version of the session. If the two versions are in different chains, the chain of the session
becomes a chain before the chain of `y`.
-/
def move (σ : Core ν) (s : ℕ) (y : ν × ℕ) : Option (Core ν) :=
  if σ.blocked s y then none
  else some { σ with
    before := σ.join s y.1
    cur := Function.update σ.cur s (some y) }

/-- Start a chain for the new version `c` in session `s`. If the session has a current
version, put its chain before the new one. -/
def newRoot (σ : Core ν) (s : ℕ) (c : ν) : Core ν where
  ver := Function.update σ.ver c (some (c, 0))
  len := Function.update σ.len c 1
  before := σ.join s c
  cur := Function.update σ.cur s (some (c, 0))

/-- The state with the new version `c` after the version with entry `y`, written in
session `s`. -/
def newChild (σ : Core ν) (s : ℕ) (y : ν × ℕ) (c : ν) : Core ν where
  ver := Function.update σ.ver c (some (y.1, y.2 + 1))
  len := Function.update σ.len y.1 (y.2 + 2)
  before := σ.before
  cur := Function.update σ.cur s (some (y.1, y.2 + 1))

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

/-- The chain checker for one key. The state `none` means that the checker found a violation. -/
def chainChecker (ν : Type) [DecidableEq ν] : OnlineChecker Unit ν where
  State := Option (Core ν)
  init := some Core.empty
  step o a := o.bind fun σ => σ.step a
  verdict o := o.isSome

end IsolationMonitoring.Chain
