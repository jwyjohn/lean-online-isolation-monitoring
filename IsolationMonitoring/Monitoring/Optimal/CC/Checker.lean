module

public import IsolationMonitoring.Checker.Online

/-!
# An online checker for CC with one key

This file defines an online checker for causal consistency (CC) on inputs with one key. The key
type is `Unit`. The state has no transaction identifier and no arrival order. It contains only
these data:

* the set of the versions (the values that are the last write of an arrival);
* a strict order on the versions;
* for each session, the last version that the session read or wrote.

The order contains the pair `(u, v)` if the writer of `u` is before the writer of `v` in each
commit order that CC permits. The file `Monitoring/Optimal/CC/Correct.lean` proves that the
checker is correct. The file `Monitoring/Optimal/CC/Exact.lean` proves that two different states
of the checker are necessary.

## Main definitions

* `Optimal.CC.OneKey.Graph ν`: a state without a violation.
* `Optimal.CC.OneKey.Graph.read σ s t`: session `s` reads the version `t`. The result is `none`
  if the read is a violation.
* `Optimal.CC.OneKey.Graph.write σ s c`: session `s` writes the new version `c`.
* `Optimal.CC.OneKey.Graph.step σ a`: the step for one arrival. An external read of a value that
  is not a version has no effect.
* `Optimal.CC.OneKey.checker ν`: the online checker. Its state is `Option (Graph ν)`, and `none`
  is the state after a violation.

## Main statements

* `Optimal.CC.OneKey.step_readTxn`, `Optimal.CC.OneKey.step_writeTxn`: the step for an arrival
  with one read and for an arrival with one write.
* `Optimal.CC.OneKey.run_concat_of_some`, `Optimal.CC.OneKey.run_concat_of_none`: the state after
  one more arrival.
* `Optimal.CC.OneKey.run_append_eq_none`: the state after a violation does not change.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.OneKey

variable {ν : Type} [DecidableEq ν]

/--
A state without a violation. `ver v` holds if an arrival has the last write `v`. `below u v` holds
if the writer of `u` is before the writer of `v` in the saturated relation. `cur s` is the last
version that session `s` read or wrote.
-/
structure Graph (ν : Type) where
  /-- The values that are versions. -/
  ver : ν → Bool
  /-- The strict order on the versions. -/
  below : ν → ν → Bool
  /-- The current version of each session. -/
  cur : ℕ → Option ν

namespace Graph

omit [DecidableEq ν] in
@[ext] theorem ext {σ τ : Graph ν} (h₁ : σ.ver = τ.ver) (h₂ : σ.below = τ.below)
    (h₃ : σ.cur = τ.cur) : σ = τ := by
  cases σ
  cases τ
  simp_all

/-- The state for the empty input. -/
def empty : Graph ν := ⟨fun _ => false, fun _ _ => false, fun _ => none⟩

/--
Session `s` reads the version `t`. Let `m` be the current version of the session. If `t` is below
`m`, the read is a violation and the result is `none`. If not, `m` and all versions below `m`
become versions below `t` and below all versions above `t`.
-/
def read (σ : Graph ν) (s : ℕ) (t : ν) : Option (Graph ν) :=
  match σ.cur s with
  | none => some { σ with cur := Function.update σ.cur s (some t) }
  | some m =>
    if t = m then some σ
    else if σ.below t m then none
    else some
      { ver := σ.ver
        below := fun x y =>
          σ.below x y || ((decide (x = m) || σ.below x m) && (decide (y = t) || σ.below t y))
        cur := Function.update σ.cur s (some t) }

/-- Session `s` writes the new version `c`. The current version of the session and all versions
below it become versions below `c`. -/
def write (σ : Graph ν) (s : ℕ) (c : ν) : Graph ν where
  ver x := decide (x = c) || σ.ver x
  below x y := σ.below x y ||
    (decide (y = c) && match σ.cur s with
      | some m => decide (x = m) || σ.below x m
      | none => false)
  cur := Function.update σ.cur s (some c)

/-- Session `s` reads the versions of the list. Two different versions in one transaction are a
violation. -/
def reads (σ : Graph ν) (s : ℕ) : List ν → Option (Graph ν)
  | [] => some σ
  | t :: ts => if ts.all (fun u => decide (u = t)) then σ.read s t else none

/-- Session `s` writes the version `c`, if the transaction has a last write. -/
def writeOpt (σ : Graph ν) (s : ℕ) : Option ν → Graph ν
  | some c => σ.write s c
  | none => σ

/--
The step for one arrival. The external reads of versions come first, then the last write. An
external read of a value that is not a version has no effect.
-/
def step (σ : Graph ν) (a : Arrival Unit ν) : Option (Graph ν) :=
  (σ.reads a.sid ((a.txn.extReads.map Prod.snd).filter σ.ver)).map
    fun τ => τ.writeOpt a.sid (a.txn.lastWrite ())

end Graph

/-- The online checker for CC with one key. The state `none` is the state after a violation. -/
def checker (ν : Type) [DecidableEq ν] : OnlineChecker Unit ν where
  State := Option (Graph ν)
  init := some Graph.empty
  step o a := o.bind fun σ => σ.step a
  verdict o := o.isSome

/-- The transaction with one read of the value `x`. -/
def readTxn (x : ν) : Txn Unit ν := ⟨[.read () x]⟩

/-- The transaction with one write of the value `c`. -/
def writeTxn (c : ν) : Txn Unit ν := ⟨[.write () c]⟩

omit [DecidableEq ν] in
@[simp] theorem extReads_readTxn (x : ν) : (readTxn x).extReads = [((), x)] := rfl

omit [DecidableEq ν] in
@[simp] theorem lastWrite_readTxn (x : ν) (k : Unit) : (readTxn x).lastWrite k = none := rfl

omit [DecidableEq ν] in
@[simp] theorem extReads_writeTxn (c : ν) : (writeTxn c).extReads = [] := rfl

omit [DecidableEq ν] in
@[simp] theorem lastWrite_writeTxn (c : ν) (k : Unit) : (writeTxn c).lastWrite k = some c := by
  simp [writeTxn, Txn.lastWrite, Txn.bufAux]

theorem intConsistent_readTxn (x : ν) : (readTxn x).IntConsistent := rfl

theorem intConsistent_writeTxn (c : ν) : (writeTxn c).IntConsistent := rfl

omit [DecidableEq ν] in
theorem not_writes_readTxn (x : ν) (k : Unit) : ¬ (readTxn x).Writes k := by
  simp [readTxn, Txn.Writes, Txn.writeKeys, Op.writeKey?]

/-- The step for one read of a version is `Graph.read`. A read of a value that is not a version
does not change the state. -/
theorem step_readTxn (σ : Graph ν) (s : ℕ) (x : ν) :
    σ.step ⟨s, readTxn x⟩ = if σ.ver x = true then σ.read s x else some σ := by
  by_cases h : σ.ver x = true
  · simp [Graph.step, Graph.reads, Graph.writeOpt, h]
  · simp [Graph.step, Graph.reads, Graph.writeOpt, h]

/-- The step for one write is `Graph.write`. -/
theorem step_writeTxn (σ : Graph ν) (s : ℕ) (c : ν) :
    σ.step ⟨s, writeTxn c⟩ = some (σ.write s c) := by
  simp [Graph.step, Graph.reads, Graph.writeOpt]

theorem run_concat_of_some {l : List (Arrival Unit ν)} {σ : Graph ν}
    (h : (checker ν).run l = some σ) (a : Arrival Unit ν) :
    (checker ν).run (l ++ [a]) = σ.step a := by
  rw [OnlineChecker.run_concat, h]
  rfl

theorem run_concat_of_none {l : List (Arrival Unit ν)} (h : (checker ν).run l = none)
    (a : Arrival Unit ν) : (checker ν).run (l ++ [a]) = none := by
  rw [OnlineChecker.run_concat, h]
  rfl

/-- The state after a violation does not change. -/
theorem run_append_eq_none {l : List (Arrival Unit ν)} (h : (checker ν).run l = none)
    (w : List (Arrival Unit ν)) : (checker ν).run (l ++ w) = none := by
  induction w using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton w a ih =>
    rw [← List.append_assoc]
    exact run_concat_of_none ih a

/-- The verdict is `true` if and only if the state is not the state after a violation. -/
theorem verdictAfter_eq_true_iff {l : List (Arrival Unit ν)} :
    (checker ν).verdictAfter l = true ↔ ∃ σ, (checker ν).run l = some σ :=
  Option.isSome_iff_exists

end IsolationMonitoring.Optimal.CC.OneKey
