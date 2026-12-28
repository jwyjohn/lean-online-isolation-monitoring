module

public import IsolationMonitoring.Monitoring.VectorTime.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith

/-!
# A family of inputs with a quadratic number of entry changes

This file gives a family of inputs. For `1 ≤ m`, the input `family m` has three sessions, two keys,
`3 * m` transactions, and `5 * m` operations. For each `m`, the input is writer-first, and it
satisfies Read Committed, Read Atomic, and Causal Consistency. For each of these three weak levels,
the explicit vector times have at least `m ^ 2` entry changes on `family m`.

## What the count means

The bound counts entry changes, and one entry can change at many arrivals. For each weak level, the
two numbers on `family m` are:

* `m ^ 2 + m * (m - 1) / 2` entry changes (`totalChanges_family`);
* `2 * m - 1` different entries that change (`ncard_allChangedEntries_family`).

At a weak level, `family m` has `5 * m` operations and at least `m ^ 2` changes to old entries. Let
a checker keep the current vector time of each transaction in a table after each arrival. If it
writes each changed entry separately, it needs at least that many writes. The count excludes the
vector time of the new transaction.

The statement is about this type of checker only. It does not apply to a different representation
of reachability. It also does not apply to a table that the checker does not keep current after each
arrival.

## The family

The keys are `x = 0` and `z = 1`. The positions `j` and `i` start at 0 and are less than `m`.

* Session 0 (A): the first transaction writes 0 to `x`. Each later transaction reads 0 from `x`.
* Session 1 (B): the transaction `i` writes `i + 1` to `x` and to `z`.
* Session 2 (C): the transaction `i` reads `i + 1` from `z` and then reads 0 from `x`.

All transactions of A arrive first, then all transactions of B, then all transactions of C.

The transaction `i` of C reads from the transaction `i` of B, and it reads `x` from the first
transaction of A. The transaction `i` of B also writes `x`. Thus each of the three weak levels gives
the inferred edge from the transaction `i` of B to the first transaction of A. The session order
continues this edge to each transaction of A. Thus each arrival of C changes the entry for session 1
of each of the `m` transactions of A. It also changes this entry of each earlier transaction of C.

## Main definitions

* `arrA`, `arrB`, `arrC`: the arrivals of the three sessions.
* `input a b c`: the first `a` arrivals of A, the first `b` arrivals of B, and the first `c`
  arrivals of C.
* `family m`: the input `input m m m`.
* `entry c t s`: an explicit function for the vector times (see `satTime_input`).
* `Below c u t`: the function `entry` says that `u` is a predecessor of `t`.

## Main statements

In this list, a weak level is a level `I ≤ .cc`: RC, RA, or CC.

* `writerFirst_family`: the family is writer-first.
* `params_family`: for `1 ≤ m`, the input `family m` has `5 * m` operations, `3 * m` transactions,
  3 sessions, and 2 keys.
* `input_sat`: for `1 ≤ a` and `c ≤ b`, the input `input a b c` satisfies each weak level.
* `family_sat`: the family satisfies each weak level.
* `family_not_sat`: for `2 ≤ m`, the input `family m` violates PC, SI, and SER.
* `satTime_input`: the exact vector times of the transactions of `input a b c`, for each weak level.
  The conditions are `1 ≤ a` and `c ≤ b`.
* `changes_arrA`, `changes_arrB`: for `1 ≤ a` and each weak level, the arrival `a` of A after
  `input a 0 0` changes no entry. The arrival `b` of B after `input a b 0` also changes no entry.
* `changedEntries_arrC`: for `1 ≤ a`, `c < b`, and each weak level, the exact set of the entries
  that the arrival `c` of C changes after `input a b c`.
* `changes_arrC`: for each weak level, the arrival `c` of C after `input a b c` changes `a + c`
  entries. The conditions are `1 ≤ a` and `c < b`.
* `le_changes_arrC`: for each weak level and `i < m`, the arrival `i` of C changes at least `m`
  entries.
* `totalChanges_input`: for `1 ≤ a`, `c ≤ b`, and each weak level, `input a b c` has exactly
  `a * c + c * (c - 1) / 2` entry changes.
* `totalChanges_family`: for each weak level, `family m` has exactly `m ^ 2 + m * (m - 1) / 2` entry
  changes.
* `sq_le_totalChanges_family`: for each weak level, `family m` has at least `m ^ 2` entry changes.
* `ncard_allChangedEntries_family`: for each weak level, exactly `2 * m - 1` different entries
  change on `family m`.
* `not_linear_totalChanges`: consider the writer-first inputs that satisfy a weak level. On these
  inputs, the total number of entry changes has no linear bound in the number of operations.
* `not_linear_totalChanges_of_bounded`: the same statement for such inputs with at most three
  sessions and at most two keys.
-/

@[expose] public section

namespace IsolationMonitoring.VectorTime

open Relation History

/-! ### The arrivals -/

/-- The arrivals of session 0 (A). The first transaction writes 0 to key 0. Each later transaction
reads 0 from key 0. -/
def arrA (j : ℕ) : Arrival ℕ ℕ := ⟨0, ⟨[if j = 0 then .write 0 0 else .read 0 0]⟩⟩

/-- The arrivals of session 1 (B). The transaction `i` writes `i + 1` to key 0 and to key 1. -/
def arrB (i : ℕ) : Arrival ℕ ℕ := ⟨1, ⟨[.write 0 (i + 1), .write 1 (i + 1)]⟩⟩

/-- The arrivals of session 2 (C). The transaction `i` reads `i + 1` from key 1 and then reads 0
from key 0. -/
def arrC (i : ℕ) : Arrival ℕ ℕ := ⟨2, ⟨[.read 1 (i + 1), .read 0 0]⟩⟩

/-- The first `a` arrivals of A, then the first `b` arrivals of B, then the first `c` arrivals
of C. -/
def input (a b c : ℕ) : List (Arrival ℕ ℕ) :=
  (List.range a).map arrA ++ (List.range b).map arrB ++ (List.range c).map arrC

/-- The family: `m` transactions of A, then `m` transactions of B, then `m` transactions of C. For
`m = 0`, the input is empty. -/
def family (m : ℕ) : List (Arrival ℕ ℕ) := input m m m

variable {a b c m i j k v : ℕ} {t u w : TxnId} {I : Level}

theorem input_succ_A (a : ℕ) : input (a + 1) 0 0 = input a 0 0 ++ [arrA a] := by
  simp [input, List.range_succ]

theorem input_succ_B (a b : ℕ) : input a (b + 1) 0 = input a b 0 ++ [arrB b] := by
  simp [input, List.range_succ]

theorem input_succ_C (a b c : ℕ) : input a b (c + 1) = input a b c ++ [arrC c] := by
  simp [input, List.range_succ]

theorem mem_input {x : Arrival ℕ ℕ} : x ∈ input a b c ↔
    (∃ j < a, x = arrA j) ∨ (∃ j < b, x = arrB j) ∨ ∃ j < c, x = arrC j := by
  simp [input, eq_comm]

/-- Let `i < m`. The input `input m m i` and then the transaction `i` of C are a prefix of
`family m`. Thus `input m m i` contains the arrivals of the family before this transaction. -/
theorem input_concat_prefix_family (h : i < m) : input m m i ++ [arrC i] <+: family m := by
  rw [← input_succ_C]
  refine ⟨((List.range m).map arrC).drop (i + 1), ?_⟩
  have e : (List.range (i + 1)).map arrC = ((List.range m).map arrC).take (i + 1) := by
    rw [← List.map_take, List.take_range, Nat.min_eq_left h]
  rw [family, input, input, e, List.append_assoc, List.take_append_drop]

/-! ### The data of the transactions -/

theorem lastWrite_arrA : (arrA j).txn.lastWrite k = some v ↔ j = 0 ∧ k = 0 ∧ v = 0 := by
  by_cases hj : j = 0
  · by_cases hk : k = 0 <;>
      simp [arrA, hj, hk, Txn.lastWrite, Txn.bufAux, eq_comm]
  · simp [arrA, hj, Txn.lastWrite, Txn.bufAux]

theorem lastWrite_arrB :
    (arrB i).txn.lastWrite k = some v ↔ (k = 0 ∨ k = 1) ∧ v = i + 1 := by
  by_cases hk : k = 1
  · simp [arrB, hk, Txn.lastWrite, Txn.bufAux, eq_comm]
  · by_cases hk' : k = 0 <;>
      simp [arrB, hk, hk', Txn.lastWrite, Txn.bufAux, eq_comm]

theorem lastWrite_arrC : (arrC i).txn.lastWrite k = none := rfl

theorem writes_arrA : (arrA j).txn.Writes k ↔ j = 0 ∧ k = 0 := by
  by_cases hj : j = 0 <;> simp [arrA, hj, Txn.Writes, Txn.writeKeys, Op.writeKey?]

theorem writes_arrB : (arrB i).txn.Writes k ↔ k = 0 ∨ k = 1 := by
  simp [arrB, Txn.Writes, Txn.writeKeys, Op.writeKey?]

theorem not_writes_arrC : ¬ (arrC i).txn.Writes k := Txn.lastWrite_eq_none.mp lastWrite_arrC

theorem extReads_arrA : (arrA j).txn.extReads = if j = 0 then [] else [(0, 0)] := by
  by_cases hj : j = 0 <;> simp [arrA, hj, Txn.extReads, Txn.extReadsAux]

theorem extReads_arrB : (arrB i).txn.extReads = [] := rfl

theorem extReads_arrC : (arrC i).txn.extReads = [(1, i + 1), (0, 0)] := rfl

theorem intConsistent_arrA : (arrA j).txn.IntConsistent := by
  by_cases hj : j = 0 <;> simp [arrA, hj, Txn.IntConsistent, Txn.intConsAux]

theorem intConsistent_arrB : (arrB i).txn.IntConsistent := rfl

theorem intConsistent_arrC : (arrC i).txn.IntConsistent := rfl

/-! ### The inputs are writer-first -/

theorem writerFirst_input_A (a : ℕ) : Admissible.writerFirst (input a 0 0) := by
  induction a with
  | zero => exact Admissible.writerFirst_nil
  | succ a ih =>
    rw [input_succ_A, Admissible.writerFirst_concat_iff]
    refine ⟨ih, differentiated_ofTrace_concat_iff.mpr ⟨ih.differentiated, ?_⟩,
      intConsistent_arrA, ?_⟩
    · intro x hx k v h₁ h₂
      rcases mem_input.mp hx with ⟨j, hj, rfl⟩ | ⟨j, hj, -⟩ | ⟨j, hj, -⟩
      · have := (lastWrite_arrA.mp h₂).1
        omega
      all_goals omega
    · intro kv hkv
      rw [extReads_arrA] at hkv
      split at hkv
      · simp at hkv
      · rw [List.mem_singleton.mp hkv, writer?_ofTrace_isSome_iff]
        exact ⟨arrA 0, mem_input.mpr (Or.inl ⟨0, by omega, rfl⟩), rfl⟩

theorem writerFirst_input_B (a b : ℕ) : Admissible.writerFirst (input a b 0) := by
  induction b with
  | zero => exact writerFirst_input_A a
  | succ b ih =>
    rw [input_succ_B, Admissible.writerFirst_concat_iff]
    refine ⟨ih, differentiated_ofTrace_concat_iff.mpr ⟨ih.differentiated, ?_⟩,
      intConsistent_arrB, by simp [extReads_arrB]⟩
    intro x hx k v h₁ h₂
    have hv := (lastWrite_arrB.mp h₂).2
    rcases mem_input.mp hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, -⟩
    · have := (lastWrite_arrA.mp h₁).2.2
      omega
    · have := (lastWrite_arrB.mp h₁).2
      omega
    · omega

/-- Each input of the form `input a b c` with `1 ≤ a` and `c ≤ b` is writer-first. -/
theorem writerFirst_input (ha : 1 ≤ a) (hc : c ≤ b) : Admissible.writerFirst (input a b c) := by
  induction c with
  | zero => exact writerFirst_input_B a b
  | succ c ih =>
    have ih := ih (Nat.le_of_succ_le hc)
    rw [input_succ_C, Admissible.writerFirst_concat_iff]
    refine ⟨ih, differentiated_ofTrace_concat_iff.mpr ⟨ih.differentiated, ?_⟩,
      intConsistent_arrC, ?_⟩
    · intro x hx k v h₁ h₂
      rw [lastWrite_arrC] at h₂
      exact absurd h₂ (by simp)
    · intro kv hkv
      rw [writer?_ofTrace_isSome_iff]
      rw [extReads_arrC, List.mem_cons, List.mem_singleton] at hkv
      rcases hkv with rfl | rfl
      · exact ⟨arrB c, mem_input.mpr (Or.inr (Or.inl ⟨c, hc, rfl⟩)),
          lastWrite_arrB.mpr ⟨Or.inr rfl, rfl⟩⟩
      · exact ⟨arrA 0, mem_input.mpr (Or.inl ⟨0, ha, rfl⟩), rfl⟩

/-- The family is writer-first: each writer arrives before its readers. -/
theorem writerFirst_family (m : ℕ) : Admissible.writerFirst (family m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Admissible.writerFirst_nil
  · exact writerFirst_input hm (le_refl m)

/-! ### Identifiers -/

theorem session_input_zero (a b c : ℕ) :
    (ofTrace (input a b c)).session 0 = (List.range a).map fun j => (arrA j).txn := by
  simp [session_ofTrace, input, List.filter_map, Function.comp_def, arrA, arrB, arrC]

theorem session_input_one (a b c : ℕ) :
    (ofTrace (input a b c)).session 1 = (List.range b).map fun j => (arrB j).txn := by
  simp [session_ofTrace, input, List.filter_map, Function.comp_def, arrA, arrB, arrC]

theorem session_input_two (a b c : ℕ) :
    (ofTrace (input a b c)).session 2 = (List.range c).map fun j => (arrC j).txn := by
  simp [session_ofTrace, input, List.filter_map, Function.comp_def, arrA, arrB, arrC]

theorem session_input_other (a b c s : ℕ) : (ofTrace (input a b c)).session (s + 3) = [] := by
  simp [session_ofTrace, input, List.filter_map, Function.comp_def, arrA, arrB, arrC]

theorem mem_input_zero : (⟨0, j⟩ : TxnId) ∈ ofTrace (input a b c) ↔ j < a := by
  simp [mem_def, session_input_zero]

theorem mem_input_one : (⟨1, j⟩ : TxnId) ∈ ofTrace (input a b c) ↔ j < b := by
  simp [mem_def, session_input_one]

theorem mem_input_two : (⟨2, j⟩ : TxnId) ∈ ofTrace (input a b c) ↔ j < c := by
  simp [mem_def, session_input_two]

theorem notMem_input_other {s : ℕ} : (⟨s + 3, j⟩ : TxnId) ∉ ofTrace (input a b c) := by
  simp [mem_def, session_input_other]

theorem txn_input_zero (h : j < a) : (ofTrace (input a b c)).txn ⟨0, j⟩ = (arrA j).txn := by
  simp [txn, session_input_zero, h]

theorem txn_input_one (h : j < b) : (ofTrace (input a b c)).txn ⟨1, j⟩ = (arrB j).txn := by
  simp [txn, session_input_one, h]

theorem txn_input_two (h : j < c) : (ofTrace (input a b c)).txn ⟨2, j⟩ = (arrC j).txn := by
  simp [txn, session_input_two, h]

/-- Each transaction of the input is a transaction of A, of B, or of C. -/
theorem mem_input_cases (h : t ∈ ofTrace (input a b c)) :
    (∃ j < a, t = ⟨0, j⟩) ∨ (∃ j < b, t = ⟨1, j⟩) ∨ ∃ j < c, t = ⟨2, j⟩ := by
  obtain ⟨s, j⟩ := t
  match s with
  | 0 => exact Or.inl ⟨j, mem_input_zero.mp h, rfl⟩
  | 1 => exact Or.inr (Or.inl ⟨j, mem_input_one.mp h, rfl⟩)
  | 2 => exact Or.inr (Or.inr ⟨j, mem_input_two.mp h, rfl⟩)
  | s + 3 => exact absurd h notMem_input_other

/-! ### The size parameters -/

/-- For `1 ≤ m`, the input `family m` has `5 * m` operations, `3 * m` transactions, three sessions,
and two keys. -/
theorem params_family (hm : 1 ≤ m) : Params.ofTrace (family m) = ⟨5 * m, 3 * m, 3, 2⟩ := by
  have hops : (ofTrace (family m)).numOps = 5 * m := by
    simp only [numOps_ofTrace, family, input, List.map_append, List.map_map, List.sum_append]
    simp [Function.comp_def, arrA, arrB, arrC, Txn.size]
    omega
  have htxns : (ofTrace (family m)).numTxns = 3 * m := by
    rw [numTxns_ofTrace]
    simp only [family, input, List.length_append, List.length_map, List.length_range]
    omega
  have hsessions : (ofTrace (family m)).numSessions = 3 := by
    refine Nat.le_antisymm (numSessions_ofTrace_le _ _ fun x hx => ?_) ?_
    · rcases mem_input.mp hx with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ <;>
        simp [arrA, arrB, arrC]
    · exact sid_lt_of_mem (t := ⟨2, 0⟩) (mem_input_two.mpr hm)
  have hkeys : (ofTrace (family m)).numKeys = 2 := by
    have e : (ofTrace (family m)).allKeys.toFinset = {0, 1} := by
      ext k
      rw [List.mem_toFinset, mem_allKeys_ofTrace, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨x, hx, hk⟩
        rcases mem_input.mp hx with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
        · by_cases hj : j = 0 <;> simp [arrA, hj] at hk <;> exact Or.inl hk
        · simpa [arrB] using hk
        · simpa [arrC, or_comm] using hk
      · intro hk
        exact ⟨arrB 0, mem_input.mpr (Or.inr (Or.inl ⟨0, hm, rfl⟩)), by simpa [arrB] using hk⟩
    rw [numKeys, keys, ← List.card_toFinset, e]
    rfl
  rw [Params.ofTrace, params, hops, htxns, hsessions, hkeys]

/-! ### The abstract history -/

theorem writer?_input_x (ha : 1 ≤ a) (hc : c ≤ b) :
    (ofTrace (input a b c)).writer? 0 0 = some ⟨0, 0⟩ := by
  refine (writer?_eq_some_iff (writerFirst_input ha hc).differentiated).mpr
    ⟨mem_input_zero.mpr ha, ?_⟩
  rw [txn_input_zero ha]
  rfl

theorem writer?_input_z (ha : 1 ≤ a) (hc : c ≤ b) (hi : i < b) :
    (ofTrace (input a b c)).writer? 1 (i + 1) = some ⟨1, i⟩ := by
  refine (writer?_eq_some_iff (writerFirst_input ha hc).differentiated).mpr
    ⟨mem_input_one.mpr hi, ?_⟩
  rw [txn_input_one hi]
  exact lastWrite_arrB.mpr ⟨Or.inr rfl, rfl⟩

/-- Let `1 ≤ a` and `c ≤ b`. The first transaction of A has no read. Each later transaction of A in
the input reads key 0 from the first transaction of A. -/
theorem reads_input_zero (ha : 1 ≤ a) (hc : c ≤ b) (hj : j < a) :
    (ofTrace (input a b c)).toAbs.reads ⟨0, j⟩ = if j = 0 then [] else [(0, ⟨0, 0⟩)] := by
  rw [toAbs_reads, txn_input_zero hj, extReads_arrA]
  split <;> simp [resolve, writer?_input_x ha hc]

/-- A transaction of B in the input has no read. -/
theorem reads_input_one (hj : j < b) : (ofTrace (input a b c)).toAbs.reads ⟨1, j⟩ = [] := by
  rw [toAbs_reads, txn_input_one hj, extReads_arrB, List.filterMap_nil]

/-- Let `1 ≤ a`, `c ≤ b`, and `j < c`. The transaction `j` of C reads key 1 from the transaction `j`
of B. Then it reads key 0 from the first transaction of A. -/
theorem reads_input_two (ha : 1 ≤ a) (hc : c ≤ b) (hj : j < c) :
    (ofTrace (input a b c)).toAbs.reads ⟨2, j⟩ = [(1, ⟨1, j⟩), (0, ⟨0, 0⟩)] := by
  rw [toAbs_reads, txn_input_two hj, extReads_arrC]
  simp [resolve, writer?_input_x ha hc, writer?_input_z ha hc (hj.trans_le hc)]

/-- Let `1 ≤ a` and `c ≤ b`. Each read of the input has one of two forms. A later transaction of A
reads key 0 from the first transaction of A. Or a transaction `j` of C reads key 1 from the
transaction `j` of B, or key 0 from the first transaction of A. -/
theorem reads_input_cases {n : ℕ} (ha : 1 ≤ a) (hc : c ≤ b)
    (h : ((ofTrace (input a b c)).toAbs.reads t)[n]? = some (k, w)) :
    (∃ j, 0 < j ∧ t = ⟨0, j⟩ ∧ k = 0 ∧ w = ⟨0, 0⟩) ∨
      ∃ j < c, t = ⟨2, j⟩ ∧ (k = 1 ∧ w = ⟨1, j⟩ ∨ k = 0 ∧ w = ⟨0, 0⟩) := by
  have hmem := List.mem_of_getElem? h
  rcases mem_input_cases (mem_of_mem_reads hmem) with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [reads_input_zero ha hc hj] at hmem
    split at hmem
    · simp at hmem
    · rename_i hj₀
      rw [List.mem_singleton, Prod.mk.injEq] at hmem
      exact Or.inl ⟨j, Nat.pos_of_ne_zero hj₀, rfl, hmem⟩
  · simp [reads_input_one hj] at hmem
  · rw [reads_input_two ha hc hj] at hmem
    refine Or.inr ⟨j, hj, rfl, ?_⟩
    simpa using hmem

/-- Only the first transaction of A and the transactions of B write a key. The first transaction
of A writes only key 0. -/
theorem writes_input_cases (h : (ofTrace (input a b c)).toAbs.Writes t k) :
    (t = ⟨0, 0⟩ ∧ k = 0) ∨ ∃ j < b, t = ⟨1, j⟩ := by
  rcases mem_input_cases (mem_of_toAbs_writes h) with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [toAbs_writes_iff, txn_input_zero hj, writes_arrA] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨j, hj, rfl⟩
  · rw [toAbs_writes_iff, txn_input_two hj] at h
    exact absurd h not_writes_arrC

/-! ### The exact vector times -/

/--
An explicit function for the vector times. The theorem `satTime_input` connects it with the vector
times of the input `input a b c`. The theorem has these conditions: the level is a weak level,
`1 ≤ a`, `c ≤ b`, and `t` is a transaction of the input.

The function describes these predecessors:

* for a transaction of A: the earlier transactions of A and the first `c` transactions of B;
* for a transaction of B: the earlier transactions of B;
* for a transaction of C: the first transaction of A, the first `c` transactions of B, and the
  earlier transactions of C.
-/
def entry (c : ℕ) (t : TxnId) (s : ℕ) : ℕ :=
  match t.sid, s with
  | 0, 0 => t.idx
  | 0, 1 => c
  | 1, 1 => t.idx
  | 2, 0 => 1
  | 2, 1 => c
  | 2, 2 => t.idx
  | _, _ => 0

/-- The function `entry` says that the transaction `u` is a predecessor of `t`. -/
def Below (c : ℕ) (u t : TxnId) : Prop := u.idx < entry c t u.sid

theorem below_irrefl (c : ℕ) (t : TxnId) : ¬ Below c t t := by
  obtain ⟨s, j⟩ := t
  match s with
  | 0 | 1 | 2 | s + 3 => simp [Below, entry]

theorem below_trans (h₁ : Below c t u) (h₂ : Below c u w) : Below c t w := by
  rcases t with ⟨_ | _ | _ | s, i⟩ <;> rcases u with ⟨_ | _ | _ | v, j⟩ <;>
    rcases w with ⟨_ | _ | _ | z, k⟩ <;>
    simp [Below, entry] at * <;> omega

/-- Let `1 ≤ a` and `c ≤ b`. A path of `so ∪ wr` that starts outside A does not go to A, and the
position does not decrease. -/
theorem idx_le_of_transGen_rel (ha : 1 ≤ a) (hc : c ≤ b)
    (h : TransGen (ofTrace (input a b c)).toAbs.rel u t) (hu : u.sid ≠ 0) :
    t.sid ≠ 0 ∧ u.idx ≤ t.idx := by
  have step : ∀ x y, (ofTrace (input a b c)).toAbs.rel x y → x.sid ≠ 0 →
      y.sid ≠ 0 ∧ x.idx ≤ y.idx := by
    rintro x y (⟨hs, hi, -⟩ | hwr) hx
    · exact ⟨hs ▸ hx, hi.le⟩
    · obtain ⟨k, hk⟩ := AbsHistory.wr_iff.mp hwr
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hk
      rcases reads_input_cases ha hc hn with ⟨j, -, -, -, rfl⟩ | ⟨j, -, rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · exact absurd rfl hx
      · exact ⟨by simp, le_refl _⟩
      · exact absurd rfl hx
  induction h with
  | single h => exact step _ _ h hu
  | tail _ h ih =>
    have h' := step _ _ h ih.1
    exact ⟨h'.1, ih.2.trans h'.2⟩

/-- Let `1 ≤ a` and `c ≤ b`. For each edge of the saturated relation for CC, the function `entry`
says that the source is a predecessor of the target. -/
theorem saturation_le_below (ha : 1 ≤ a) (hc : c ≤ b) :
    (ofTrace (input a b c)).toAbs.saturation .cc ≤ Below c := by
  rintro u t ((⟨hs, hi, ht⟩ | hwr) | ⟨t₃, n, k, hr, hne, hw, hp⟩)
  · obtain ⟨s, i⟩ := u
    rcases mem_input_cases ht with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
      · obtain rfl : s = _ := hs
        exact hi
  · obtain ⟨k, hk⟩ := AbsHistory.wr_iff.mp hwr
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hk
    rcases reads_input_cases ha hc hn with ⟨j, hj, rfl, -, rfl⟩ | ⟨j, hj, rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact hj
    · exact hj
    · exact Nat.zero_lt_one
  · rcases reads_input_cases ha hc hr with ⟨j, -, rfl, -, rfl⟩ | ⟨j, hj, rfl, h⟩
    · rcases writes_input_cases hw with ⟨rfl, -⟩ | ⟨i, -, rfl⟩
      · exact absurd rfl hne
      · exact absurd rfl (idx_le_of_transGen_rel ha hc hp (by simp)).1
    · rcases writes_input_cases hw with ⟨rfl, rfl⟩ | ⟨i, -, rfl⟩
      · rcases h with ⟨h, -⟩ | ⟨-, rfl⟩
        · exact absurd h (by decide)
        · exact absurd rfl hne
      · have hij : i ≤ j := (idx_le_of_transGen_rel ha hc hp (by simp)).2
        rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact Nat.lt_of_le_of_ne hij fun e => hne (congrArg (TxnId.mk 1) e)
        · exact Nat.lt_of_le_of_lt hij hj

/-- Let `1 ≤ a` and `c ≤ b`. For each path of the saturated relation of a weak level, the function
`entry` says that the source is a predecessor of the target. -/
theorem below_of_transGen (hI : I ≤ .cc) (ha : 1 ≤ a) (hc : c ≤ b)
    (h : TransGen ((ofTrace (input a b c)).toAbs.saturation I) u t) : Below c u t := by
  have hle := _root_.le_trans (AbsHistory.saturation_mono_level hI (le_refl _))
    (saturation_le_below ha hc)
  induction h with
  | single h => exact hle _ _ h
  | tail _ h ih => exact below_trans ih (hle _ _ h)

/-- Let `1 ≤ a`, `c ≤ b`, and `i < c`. For each weak level, the saturated relation has an edge from
the transaction `i` of B to the first transaction of A. The proof uses the reads of the
transaction `i` of C. -/
theorem saturation_arrB_arrA (ha : 1 ≤ a) (hc : c ≤ b) (hi : i < c) (hI : I ≤ .cc) :
    (ofTrace (input a b c)).toAbs.saturation I ⟨1, i⟩ ⟨0, 0⟩ := by
  refine AbsHistory.saturation_mono_level (Level.rc_le I) hI _ _ (Or.inr ?_)
  refine ⟨⟨2, i⟩, 1, 0, by simp [reads_input_two ha hc hi], by simp, ?_, 0, Nat.zero_lt_one,
    by simp [reads_input_two ha hc hi]⟩
  rw [toAbs_writes_iff, txn_input_one (hi.trans_le hc)]
  exact writes_arrB.mpr (Or.inl rfl)

/-- Let `1 ≤ a` and `c ≤ b`, and let `t` be a transaction of the input. If the function `entry` says
that `u` is a predecessor of `t`, then `u` reaches `t` in the saturated relation of each weak
level. -/
theorem transGen_of_below (hI : I ≤ .cc) (ha : 1 ≤ a) (hc : c ≤ b)
    (ht : t ∈ ofTrace (input a b c)) (h : Below c u t) :
    TransGen ((ofTrace (input a b c)).toAbs.saturation I) u t := by
  have hso : ∀ {x y}, (ofTrace (input a b c)).so x y →
      (ofTrace (input a b c)).toAbs.saturation I x y := fun h => so_le_saturation _ I _ _ h
  have hBA : ∀ i < c, ∀ j < a,
      TransGen ((ofTrace (input a b c)).toAbs.saturation I) ⟨1, i⟩ ⟨0, j⟩ := by
    intro i hi j hj
    have h₁ := TransGen.single (saturation_arrB_arrA ha hc hi hI)
    rcases Nat.eq_zero_or_pos j with rfl | hj₀
    · exact h₁
    · exact h₁.tail (hso ⟨rfl, hj₀, mem_input_zero.mpr hj⟩)
  have hAC : ∀ j < c, (ofTrace (input a b c)).toAbs.saturation I ⟨0, 0⟩ ⟨2, j⟩ := by
    intro j hj
    refine Or.inl (Or.inr (AbsHistory.wr_iff.mpr ⟨0, ?_⟩))
    simp [AbsHistory.wrK, reads_input_two ha hc hj]
  obtain ⟨s, i⟩ := u
  unfold Below at h
  rcases mem_input_cases ht with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · match s with
    | 0 => exact TransGen.single (hso ⟨rfl, h, ht⟩)
    | 1 => exact hBA i h j hj
    | s + 2 => simp [entry] at h
  · match s with
    | 0 => simp [entry] at h
    | 1 => exact TransGen.single (hso ⟨rfl, h, ht⟩)
    | s + 2 => simp [entry] at h
  · match s with
    | 0 =>
      obtain rfl : i = 0 := Nat.lt_one_iff.mp h
      exact TransGen.single (hAC j hj)
    | 1 => exact (hBA i h 0 ha).tail (hAC j hj)
    | 2 => exact TransGen.single (hso ⟨rfl, h, ht⟩)
    | s + 3 => simp [entry] at h

/--
**The exact vector times.** Let `1 ≤ a` and `c ≤ b`, and let `t` be a transaction of the input
`input a b c`. For each weak level, the entry for session `s` in the vector time of `t` is
`entry c t s`.
-/
theorem satTime_input (hI : I ≤ .cc) (ha : 1 ≤ a) (hc : c ≤ b) (ht : t ∈ ofTrace (input a b c))
    (s : ℕ) : satTime I (ofTrace (input a b c)) t s = entry c t s := by
  refine eq_of_forall_lt_iff fun i => ?_
  rw [satTime, ← mem_and_transGen_iff_lt_vtime (so_le_saturation _ I)]
  constructor
  · rintro ⟨-, h⟩
    exact below_of_transGen hI ha hc h
  · intro h
    have h' := transGen_of_below (u := ⟨s, i⟩) hI ha hc ht h
    refine ⟨?_, h'⟩
    obtain ⟨w, hw, -⟩ := TransGen.head'_iff.mp h'
    rcases hw with hw | ⟨_, _, _, _, _, hw, _⟩
    · exact mem_ids.mp ((toAbs_support _).rel_left hw)
    · exact mem_of_toAbs_writes hw

/-! ### The verdicts -/

/-- Each input of the form `input a b c` with `1 ≤ a` and `c ≤ b` satisfies each weak level. -/
theorem input_sat (hI : I ≤ .cc) (ha : 1 ≤ a) (hc : c ≤ b) : ofTrace (input a b c) ⊨ I :=
  (sat_iff_acyclic hI).mpr
    (acyclic_iff.mpr fun t ht => below_irrefl c t (below_of_transGen hI ha hc ht))

/-- The family satisfies Read Committed, Read Atomic, and Causal Consistency. -/
theorem family_sat (hI : I ≤ .cc) (m : ℕ) : ofTrace (family m) ⊨ I := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · cases I <;> decide
  · exact input_sat hI hm (le_refl m)

/-- For `2 ≤ m`, the input `family m` violates Prefix Consistency, Snapshot Isolation, and
Serializability. -/
theorem family_not_sat (hI : .pc ≤ I) (hm : 2 ≤ m) : ¬ ofTrace (family m) ⊨ I := by
  intro hs
  have ha : 1 ≤ m := by omega
  obtain ⟨co, hco⟩ := hs.mono hI
  have := hco.strictTotal
  -- The transaction 1 of B is before the first transaction of A.
  have h₁ : co ⟨1, 1⟩ ⟨0, 0⟩ :=
    (hco.mono (show Level.cc ≤ .pc by decide)).saturation_le (le_refl _) _ _
      (saturation_arrB_arrA ha (le_refl m) (by omega) (le_refl _))
  have hr := reads_input_two ha (le_refl m) (show 0 < m by omega)
  have h₂ : (ofTrace (family m)).toAbs.rel ⟨0, 0⟩ ⟨2, 0⟩ :=
    Or.inr (AbsHistory.wr_iff.mpr ⟨0, by simp [AbsHistory.wrK, family, hr]⟩)
  have hw : (ofTrace (family m)).toAbs.Writes ⟨1, 1⟩ 1 := by
    rw [toAbs_writes_iff, family, txn_input_one (by omega)]
    exact writes_arrB.mpr (Or.inr rfl)
  -- The transaction 0 of C reads key 1 from the transaction 0 of B.
  have h₃ : co ⟨1, 1⟩ ⟨1, 0⟩ :=
    hco.ax ⟨2, 0⟩ 0 1 ⟨1, 0⟩ ⟨1, 1⟩ (by simp [family, hr]) (by simp) hw
      ⟨⟨0, 0⟩, ReflTransGen.single h₁, h₂⟩
  have h₄ : co ⟨1, 0⟩ ⟨1, 1⟩ :=
    hco.rel_le _ _ (Or.inl ⟨rfl, Nat.zero_lt_one, mem_input_one.mpr (by omega)⟩)
  exact Std.Irrefl.irrefl (r := co) _ (IsTrans.trans _ _ _ h₃ h₄)

/-! ### The entry changes -/

/-- Let `1 ≤ a`. For each weak level, the arrival `a` of A after `input a 0 0` changes no entry. -/
theorem changes_arrA (hI : I ≤ .cc) (ha : 1 ≤ a) : changes I (input a 0 0) (arrA a) = 0 := by
  refine (Set.ncard_eq_zero (finite_changedEntries _ _ _)).mpr
    (Set.eq_empty_of_forall_notMem ?_)
  rintro ⟨t, s⟩ ⟨ht, hne⟩
  refine hne ?_
  have ht' := mem_of_le (ofTrace_le_of_prefix (List.prefix_append (input a 0 0) [arrA a])) ht
  rw [← input_succ_A] at ht' ⊢
  rw [satTime_input hI ha (le_refl 0) ht, satTime_input hI (by omega) (le_refl 0) ht']

/-- Let `1 ≤ a`. For each weak level, the arrival `b` of B after `input a b 0` changes no entry. -/
theorem changes_arrB (hI : I ≤ .cc) (ha : 1 ≤ a) : changes I (input a b 0) (arrB b) = 0 := by
  refine (Set.ncard_eq_zero (finite_changedEntries _ _ _)).mpr
    (Set.eq_empty_of_forall_notMem ?_)
  rintro ⟨t, s⟩ ⟨ht, hne⟩
  refine hne ?_
  have ht' := mem_of_le (ofTrace_le_of_prefix (List.prefix_append (input a b 0) [arrB b])) ht
  rw [← input_succ_B] at ht' ⊢
  rw [satTime_input hI ha (Nat.zero_le _) ht, satTime_input hI ha (Nat.zero_le _) ht']

/-- Let `1 ≤ a` and `c < b`. Let the level be a weak level. The arrival `c` of C after `input a b c`
changes the entry for session 1 of each transaction of A and of each earlier transaction of C. It
changes no other entry. -/
theorem changedEntries_arrC (hI : I ≤ .cc) (ha : 1 ≤ a) (hc : c < b) :
    changedEntries I (input a b c) (arrC c) =
      (((Finset.range a).image (fun j => ((⟨0, j⟩ : TxnId), 1)) ∪
        (Finset.range c).image (fun j => ((⟨2, j⟩ : TxnId), 1)) : Finset (TxnId × ℕ)) :
          Set (TxnId × ℕ)) := by
  ext ⟨t, s⟩
  simp only [Finset.coe_union, Finset.coe_image, Finset.coe_range, Set.mem_union, Set.mem_image,
    Set.mem_Iio, Prod.mk.injEq]
  by_cases ht : t ∈ ofTrace (input a b c)
  · have ht' := mem_of_le (ofTrace_le_of_prefix (List.prefix_append (input a b c) [arrC c])) ht
    change (t ∈ ofTrace (input a b c) ∧ satTime I _ t s ≠ satTime I _ t s) ↔ _
    rw [← input_succ_C] at ht' ⊢
    rw [and_iff_right ht, satTime_input hI ha hc.le ht, satTime_input hI ha hc ht']
    rcases mem_input_cases ht with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
      rcases s with _ | _ | _ | s <;> simp [entry, hj]
  · refine iff_of_false (fun h => ht h.1) ?_
    rintro (⟨j, hj, rfl, -⟩ | ⟨j, hj, rfl, -⟩)
    · exact ht (mem_input_zero.mpr hj)
    · exact ht (mem_input_two.mpr hj)

/--
**The exact number of changes of one step.** Let `1 ≤ a` and `c < b`. For each weak level, the
arrival `c` of C after `input a b c` changes `a + c` entries.
-/
theorem changes_arrC (hI : I ≤ .cc) (ha : 1 ≤ a) (hc : c < b) :
    changes I (input a b c) (arrC c) = a + c := by
  have hinj : ∀ s : ℕ, Function.Injective fun j => ((⟨s, j⟩ : TxnId), 1) := by
    intro s j j' h
    simpa using h
  rw [changes, changedEntries_arrC hI ha hc, Set.ncard_coe_finset, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (hinj 0), Finset.card_image_of_injective _ (hinj 2),
    Finset.card_range, Finset.card_range]
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j', -, h⟩ := Finset.mem_image.mp hx'
  simp at h

/--
**The step.** Let `i < m`. For RC, RA, and CC, the arrival of the transaction `i` of C after
`input m m i` changes at least `m` entries. The input `input m m i` contains the arrivals of
`family m` before this transaction (`input_concat_prefix_family`).
-/
theorem le_changes_arrC (hI : I ≤ .cc) (hi : i < m) : m ≤ changes I (input m m i) (arrC i) := by
  rw [changes_arrC hI (by omega) hi]
  exact Nat.le_add_right _ _

theorem totalChanges_input_A (hI : I ≤ .cc) (a : ℕ) : totalChanges I (input a 0 0) = 0 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [input_succ_A, totalChanges_concat, ih, Nat.zero_add]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact changes_nil I (arrA 0)
    · exact changes_arrA hI ha

theorem totalChanges_input_B (hI : I ≤ .cc) (ha : 1 ≤ a) (b : ℕ) :
    totalChanges I (input a b 0) = 0 := by
  induction b with
  | zero => exact totalChanges_input_A hI a
  | succ b ih => rw [input_succ_B, totalChanges_concat, ih, changes_arrB hI ha]

/-- Let `1 ≤ a` and `c ≤ b`. For each weak level, the input `input a b c` has exactly
`a * c + c * (c - 1) / 2` entry changes. -/
theorem totalChanges_input (hI : I ≤ .cc) (ha : 1 ≤ a) (hc : c ≤ b) :
    totalChanges I (input a b c) = a * c + c * (c - 1) / 2 := by
  have h : totalChanges I (input a b c) = ∑ i ∈ Finset.range c, (a + i) := by
    induction c with
    | zero => exact totalChanges_input_B hI ha b
    | succ c ih =>
      rw [input_succ_C, totalChanges_concat, ih (Nat.le_of_succ_le hc), changes_arrC hI ha hc,
        Finset.sum_range_succ]
  rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Finset.sum_range_id, Nat.mul_comm c a]

/--
**The exact total.** For RC, RA, and CC, the input `family m` has exactly `m ^ 2 + m * (m - 1) / 2`
entry changes. If an entry changes at many arrivals, the total counts each of these changes. The
theorem `ncard_allChangedEntries_family` counts the different entries.
-/
theorem totalChanges_family (hI : I ≤ .cc) (m : ℕ) :
    totalChanges I (family m) = m ^ 2 + m * (m - 1) / 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · rw [family, totalChanges_input hI hm (le_refl m), Nat.pow_two]

/--
**The total.** For RC, RA, and CC, the input `family m` has at least `m ^ 2` entry changes. The
total counts each change of an entry. For `1 ≤ m`, the input has `5 * m` operations
(`params_family`).
-/
theorem sq_le_totalChanges_family (hI : I ≤ .cc) (m : ℕ) :
    m ^ 2 ≤ totalChanges I (family m) := by
  rw [totalChanges_family hI]
  exact Nat.le_add_right _ _

/-! ### The different entries that change -/

/-- Let `1 ≤ a`. For each weak level, the arrivals of A and B change no entry. -/
theorem allChangedEntries_input_B (hI : I ≤ .cc) (ha : 1 ≤ a) (b : ℕ) :
    allChangedEntries I (input a b 0) = ∅ := by
  refine (Set.ncard_eq_zero (finite_allChangedEntries _ _)).mp (Nat.le_zero.mp ?_)
  exact (ncard_allChangedEntries_le _ _).trans (totalChanges_input_B hI ha b).le

/-- Let `1 ≤ a` and `c < b`. For each weak level, the arrival `c` of C changes each entry that an
earlier arrival changed. Thus the entries that this arrival changes are all the different entries
that change on `input a b (c + 1)`. -/
theorem allChangedEntries_input_succ (hI : I ≤ .cc) (ha : 1 ≤ a) (hc : c < b) :
    allChangedEntries I (input a b (c + 1)) = changedEntries I (input a b c) (arrC c) := by
  induction c with
  | zero => rw [input_succ_C, allChangedEntries_concat, allChangedEntries_input_B hI ha,
      Set.empty_union]
  | succ c ih =>
    rw [input_succ_C, allChangedEntries_concat, ih (Nat.lt_of_succ_lt hc)]
    refine Set.union_eq_right.mpr ?_
    rw [changedEntries_arrC hI ha (Nat.lt_of_succ_lt hc), changedEntries_arrC hI ha hc,
      Finset.coe_subset]
    exact Finset.union_subset_union (Finset.Subset.refl _)
      (Finset.image_subset_image (Finset.range_mono (Nat.le_succ c)))

/--
**The number of different entries that change.** For RC, RA, and CC, exactly `2 * m - 1` different
entries change on `family m`. For `m = 0`, this number is 0. The theorem `totalChanges_family`
counts each change of these entries.
-/
theorem ncard_allChangedEntries_family (hI : I ≤ .cc) (m : ℕ) :
    (allChangedEntries I (family m)).ncard = 2 * m - 1 := by
  cases m with
  | zero =>
    change (allChangedEntries I ([] : List (Arrival ℕ ℕ))).ncard = 0
    rw [allChangedEntries_nil, Set.ncard_empty]
  | succ c =>
    have h := changes_arrC (I := I) (a := c + 1) (b := c + 1) (c := c) hI (by omega) (by omega)
    rw [family, allChangedEntries_input_succ hI (by omega) (by omega)]
    refine h.trans ?_
    omega

/-! ### No linear bound -/

/--
**No linear bound for three sessions and two keys.** Let the level be RC, RA, or CC. Consider the
inputs with these properties:

* the input is writer-first and satisfies the level;
* the input has at most three sessions and at most two keys.

Let `n` be the number of operations of an input. On these inputs, no constant `c` gives the bound
`c * (n + 1)` for the total number of entry changes.
-/
theorem not_linear_totalChanges_of_bounded (hI : I ≤ .cc) :
    ¬ ∃ c : ℕ, ∀ l : List (Arrival ℕ ℕ), Admissible.writerFirst l → ofTrace l ⊨ I →
      (Params.ofTrace l).sessions ≤ 3 → (Params.ofTrace l).keys ≤ 2 →
        totalChanges I l ≤ c * ((Params.ofTrace l).ops + 1) := by
  rintro ⟨c, h⟩
  have hp := params_family (m := 6 * c + 1) (by omega)
  have h₁ := h (family (6 * c + 1)) (writerFirst_family _) (family_sat hI _) (by simp [hp])
    (by simp [hp])
  have h₂ := (sq_le_totalChanges_family hI (6 * c + 1)).trans h₁
  rw [hp] at h₂
  simp only at h₂
  nlinarith

/--
**No linear bound.** Let the level be RC, RA, or CC. Consider the writer-first inputs that satisfy
the level. Let `n` be the number of operations of an input. On these inputs, no constant `c` gives
the bound `c * (n + 1)` for the total number of entry changes.
-/
theorem not_linear_totalChanges (hI : I ≤ .cc) :
    ¬ ∃ c : ℕ, ∀ l : List (Arrival ℕ ℕ), Admissible.writerFirst l → ofTrace l ⊨ I →
      totalChanges I l ≤ c * ((Params.ofTrace l).ops + 1) := by
  rintro ⟨c, h⟩
  exact not_linear_totalChanges_of_bounded hI ⟨c, fun l h₁ h₂ _ _ => h l h₁ h₂⟩

end IsolationMonitoring.VectorTime
