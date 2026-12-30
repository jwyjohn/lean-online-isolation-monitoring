module

public import IsolationMonitoring.Checker.Online
public import Mathlib.Data.Finmap
public import Mathlib.Data.Finset.Prod

/-!
# An online checker for CC with one key

This file defines an online checker for causal consistency (CC) on inputs with one key.
The key type is `Unit`. Values have decidable equality. A successful run on an input without a
late writer stores no transaction identifier or arrival order. It stores only the following data.

* The set of versions consists of the last writes of the arrivals.
* A strict order relates versions.
* Each session keeps the last version that it read or wrote, if any.

The order relates `u` to `v` when a nonempty path in CC saturation leads from the writer of `u`
to the writer of `v`. The file `CC/Correct.lean` proves correctness on
`Admissible.noLateWriter`. For infinitely many values, `CC/Exact.lean` proves that different
states on this domain imply distinguishable inputs. The comparison requires other checkers to
be correct on this full domain.

## Execution

The graph stores two finite sets and a finite map. The map has at most one entry per
session. Each lookup uses only the current data. A read that adds a new edge also adds
the pairs for all paths through this edge. A read of the current version keeps the graph.
Both CC checkers use `Optimal.CC.Table.row` to read a finite set of pairs.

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

* `Optimal.CC.OneKey.Graph.ext`: the three lookup functions determine the finite data.
* `Optimal.CC.OneKey.Graph.below_join` and `Optimal.CC.OneKey.Graph.below_write`: these
  formulas give the order after a read that adds an edge and after a write.
* `Optimal.CC.OneKey.step_readTxn`, `Optimal.CC.OneKey.step_writeTxn`: the step for an arrival
  with one read and for an arrival with one write.
* `Optimal.CC.OneKey.run_concat_of_some`, `Optimal.CC.OneKey.run_concat_of_none`: the state after
  one more arrival.
* `Optimal.CC.OneKey.run_append_eq_none`: the state after a violation does not change.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC

namespace Table

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- The values in row `i` of a finite table of pairs. -/
def row (T : Finset (α × β)) (i : α) : Finset β :=
  (T.filter fun p => p.1 = i).image Prod.snd

/-- A row contains a value exactly when the table contains the corresponding pair. -/
theorem mem_row {T : Finset (α × β)} {i : α} {x : β} :
    x ∈ row T i ↔ (i, x) ∈ T := by
  simp only [row, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h, rfl⟩, rfl⟩
    exact h
  · exact fun h => ⟨(i, x), ⟨h, rfl⟩, rfl⟩

/-- Each row of the empty table is empty. -/
@[simp] theorem row_empty (i : α) : row (∅ : Finset (α × β)) i = ∅ := by
  ext x
  simp [mem_row]

/-- Equal rows at every index determine equal tables. -/
theorem eq_of_row_eq {T U : Finset (α × β)} (h : row T = row U) : T = U := by
  apply Finset.ext
  rintro ⟨i, x⟩
  rw [← mem_row, ← mem_row, h]

end Table

namespace OneKey

variable {ν : Type} [DecidableEq ν]

/--
After a successful run on an input without a late writer, `ver v` holds exactly for last writes
`v` of arrivals. The condition `below u v` means that a nonempty path in CC saturation leads
from the writer of `u` to the writer of `v`. The entry `cur s` gives the last version that
session `s` read or wrote, if any.
-/
structure Graph (ν : Type) where
  /-- The values that are versions. -/
  versions : Finset ν
  /-- The pairs of the strict order on versions. -/
  pairs : Finset (ν × ν)
  /-- At most one current version for each session. -/
  sessions : Finmap (fun _ : ℕ => ν)

/-- Compare the versions, pairs and session maps of two graphs. -/
instance instDecidableEqGraph : DecidableEq (Graph ν)
  | ⟨v, p, s⟩, ⟨w, q, t⟩ =>
    decidable_of_iff (v = w ∧ p = q ∧ s = t) (by simp only [Graph.mk.injEq])

namespace Graph

/-- Test whether a value is a version. -/
def ver (σ : Graph ν) (x : ν) : Bool := decide (x ∈ σ.versions)

/-- Test whether `x` is below `y` in the current order. -/
def below (σ : Graph ν) (x y : ν) : Bool := decide ((x, y) ∈ σ.pairs)

/-- Look up the current version of session `s`, if any. -/
def cur (σ : Graph ν) (s : ℕ) : Option ν := σ.sessions.lookup s

/-- The results of all version, order and session lookups determine the graph. -/
@[ext] theorem ext {σ τ : Graph ν} (h₁ : σ.ver = τ.ver) (h₂ : σ.below = τ.below)
    (h₃ : σ.cur = τ.cur) : σ = τ := by
  have hv : σ.versions = τ.versions := by
    ext x
    simpa only [ver, decide_eq_true_eq] using Bool.eq_iff_iff.mp (congrFun h₁ x)
  have hp : σ.pairs = τ.pairs := by
    apply Table.eq_of_row_eq
    funext x
    ext y
    rw [Table.mem_row, Table.mem_row]
    simpa only [below, decide_eq_true_eq] using Bool.eq_iff_iff.mp (congrFun (congrFun h₂ x) y)
  have hs : σ.sessions = τ.sessions := Finmap.ext_lookup fun s => congrFun h₃ s
  cases σ
  cases τ
  exact Graph.mk.injEq .. |>.mpr ⟨hv, hp, hs⟩

/-- The state for the empty input. -/
def empty : Graph ν := ⟨∅, ∅, ∅⟩

/-- The version `m` and all versions below it. -/
def lower (σ : Graph ν) (m : ν) : Finset ν :=
  insert m ((σ.pairs.filter fun p => p.2 = m).image Prod.fst)

/-- The lower set contains `m` and the sources of pairs that end at `m`. -/
theorem mem_lower {σ : Graph ν} {m x : ν} :
    x ∈ σ.lower m ↔ x = m ∨ (x, m) ∈ σ.pairs := by
  simp only [lower, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨⟨a, b⟩, ⟨h, rfl⟩, rfl⟩
    exact h
  · exact fun h => ⟨(x, m), ⟨h, rfl⟩, rfl⟩

/-- Set the current version of session `s` to `t`. -/
def setCur (σ : Graph ν) (s : ℕ) (t : ν) : Graph ν :=
  { σ with sessions := σ.sessions.insert s t }

/-- An update of the session map keeps the version set. -/
theorem ver_setCur (σ : Graph ν) (s : ℕ) (t : ν) : (σ.setCur s t).ver = σ.ver := rfl

/-- An update of the session map keeps the order. -/
theorem below_setCur (σ : Graph ν) (s : ℕ) (t : ν) : (σ.setCur s t).below = σ.below := rfl

omit [DecidableEq ν] in
/-- The lookup gives `t` for session `s` and keeps the other entries. -/
theorem cur_setCur (σ : Graph ν) (s : ℕ) (t : ν) :
    (σ.setCur s t).cur = Function.update σ.cur s (some t) := by
  funext i
  by_cases h : i = s
  · subst i
    simp [cur, setCur]
  · simp [cur, setCur, h]

/-- Pair each version at or below `m` with each version at or above `t`.
Make `t` current for session `s`. -/
def join (σ : Graph ν) (s : ℕ) (m t : ν) : Graph ν :=
  { σ.setCur s t with pairs := σ.pairs ∪ σ.lower m ×ˢ insert t (Table.row σ.pairs t) }

/-- Adding an edge keeps the version set. -/
theorem ver_join (σ : Graph ν) (s : ℕ) (m t : ν) : (σ.join s m t).ver = σ.ver := rfl

/-- After the read, the session lookup gives `t` for `s` and keeps the other entries. -/
theorem cur_join (σ : Graph ν) (s : ℕ) (m t : ν) :
    (σ.join s m t).cur = Function.update σ.cur s (some t) :=
  σ.cur_setCur s t

/-- The new order contains exactly the old pairs and the pairs for the added edge. -/
theorem below_join (σ : Graph ν) (s : ℕ) (m t x y : ν) :
    (σ.join s m t).below x y = (σ.below x y ||
      ((decide (x = m) || σ.below x m) && (decide (y = t) || σ.below t y))) := by
  rw [Bool.eq_iff_iff]
  simp only [below, join, decide_eq_true_eq, Finset.mem_union, Finset.mem_product,
    mem_lower, Finset.mem_insert, Table.mem_row, Bool.or_eq_true, Bool.and_eq_true]

/--
Session `s` reads version `t`. If the session has no current version, `t` becomes current.
Otherwise let `m` be its current version. If `t = m`, the state stays the same. For `t ≠ m`,
the result is `none` if `t` is below `m`. Otherwise `t` becomes current. The checker puts `m`
and all versions below `m` below `t` and all versions above `t`.
-/
def read (σ : Graph ν) (s : ℕ) (t : ν) : Option (Graph ν) :=
  match σ.cur s with
  | none => some (σ.setCur s t)
  | some m =>
    if t = m then some σ
    else if σ.below t m then none
    else some (σ.join s m t)

/-- Session `s` writes the new version `c`. The current version of the session and all versions
below it become versions below `c`. -/
def write (σ : Graph ν) (s : ℕ) (c : ν) : Graph ν where
  versions := insert c σ.versions
  pairs := σ.pairs ∪ (match σ.cur s with
    | some m => σ.lower m
    | none => ∅) ×ˢ {c}
  sessions := σ.sessions.insert s c

/-- After the write, the session lookup gives `c` for `s` and keeps the other entries. -/
theorem cur_write (σ : Graph ν) (s : ℕ) (c : ν) :
    (σ.write s c).cur = Function.update σ.cur s (some c) :=
  σ.cur_setCur s c

/-- After the write, the version set contains exactly `c` and the old versions. -/
theorem ver_write (σ : Graph ν) (s : ℕ) (c x : ν) :
    (σ.write s c).ver x = (decide (x = c) || σ.ver x) := by
  rw [Bool.eq_iff_iff]
  simp [write, ver]

/-- Each new pair ends at `c`. Its source is the old current version or a version below it. -/
theorem below_write (σ : Graph ν) (s : ℕ) (c x y : ν) :
    (σ.write s c).below x y = (σ.below x y ||
      (decide (y = c) && match σ.cur s with
        | some m => decide (x = m) || σ.below x m
        | none => false)) := by
  rw [Bool.eq_iff_iff]
  cases h : σ.cur s with
  | none => simp [write, below, h]
  | some m =>
    simp only [write, below, h, decide_eq_true_eq, Finset.mem_union, Finset.mem_product,
      mem_lower, Finset.mem_singleton, Bool.or_eq_true, Bool.and_eq_true]
    exact or_congr Iff.rfl and_comm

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

/-- Compare two states by their finite data, including the state after a violation. -/
instance instDecidableEqState : DecidableEq (checker ν).State :=
  inferInstanceAs (DecidableEq (Option (Graph ν)))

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

end OneKey

end IsolationMonitoring.Optimal.CC
