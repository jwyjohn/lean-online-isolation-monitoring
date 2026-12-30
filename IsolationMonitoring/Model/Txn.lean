module

public import IsolationMonitoring.Model.Op
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Logic.Function.Basic

/-!
# Transactions

A transaction is a list of operations. The list order is the program order. Version 1 of the
framework contains committed transactions only.

## Main definitions

* `Txn κ ν`: a transaction.
* `Txn.writeKeys`, `Txn.Writes`: the keys that the transaction writes.
* `Txn.size t`: the number of operations.
* `Txn.lastWrite t k`: the last value that `t` writes to key `k`, if there is one. The search for
  the writer of a read uses this value.
* `Txn.writes t` collects these key and value pairs for natural number keys and values.
* `Txn.extReads t`: the external reads, in program order. A read is external if `t` has no earlier
  write of the key.
* `Txn.IntConsistent t`: internal consistency. A read of a key after a write of that key in the
  same transaction returns the value of the latest such write.

## Main statements

* `Txn.mem_ops_of_mem_extReads`, `Txn.mem_ops_of_lastWrite`: an external read and a last write are
  operations of the transaction.
* `Txn.length_extReads_le_size`: a transaction has at most as many external reads as operations.
* `Txn.mem_writes` characterizes the pairs in `Txn.writes` by `Txn.lastWrite`.
* `Txn.reads_spec` gives the writes, internal consistency and external reads of a list of reads.

## Implementation

The three functions `bufAux`, `extReadsAux`, and `intConsAux` go through the operations with a
write buffer `w : κ → Option ν`. The buffer contains the latest value that the transaction wrote
to each key. The database model (`Database/Store.lean`) uses the same recursion. Thus the
connection between the two is a direct induction.
-/

@[expose] public section

namespace IsolationMonitoring

/-- A transaction: a list of operations in program order. -/
structure Txn (κ ν : Type) where
  /-- The operations in program order. -/
  ops : List (Op κ ν)
deriving DecidableEq, Repr

/-- The key of a write. -/
def Op.writeKey? {κ ν : Type} : Op κ ν → Option κ
  | .write k _ => some k
  | .read .. => none

namespace Txn

variable {κ ν : Type}

/-- The transaction with no operation. -/
def nil : Txn κ ν := ⟨[]⟩

instance : Inhabited (Txn κ ν) := ⟨nil⟩

/-- The number of operations. -/
def size (t : Txn κ ν) : ℕ := t.ops.length

/-- The keys of the writes, in program order. A key can occur more than one time. -/
def writeKeys (t : Txn κ ν) : List κ := t.ops.filterMap Op.writeKey?

/-- `t.Writes k`: the transaction has a write of key `k`. -/
abbrev Writes (t : Txn κ ν) (k : κ) : Prop := k ∈ t.writeKeys

@[simp] theorem writeKeys_nil : (nil : Txn κ ν).writeKeys = [] := rfl

variable [DecidableEq κ]

/-- The write buffer after the operations `ops`, if the buffer was `w` before. -/
def bufAux (w : κ → Option ν) : List (Op κ ν) → κ → Option ν
  | [] => w
  | .read .. :: os => bufAux w os
  | .write k v :: os => bufAux (Function.update w k (some v)) os

/-- The value of the last write of key `k`, if the transaction writes `k`. -/
def lastWrite (t : Txn κ ν) (k : κ) : Option ν := bufAux (fun _ => none) t.ops k

/-- The external reads of `ops`, if the write buffer was `w` before. -/
def extReadsAux (w : κ → Option ν) : List (Op κ ν) → List (κ × ν)
  | [] => []
  | .read k v :: os =>
    if (w k).isSome then extReadsAux w os else (k, v) :: extReadsAux w os
  | .write k v :: os => extReadsAux (Function.update w k (some v)) os

/--
The external reads in program order: the reads of a key before the first write of that key in
the transaction.
-/
def extReads (t : Txn κ ν) : List (κ × ν) := extReadsAux (fun _ => none) t.ops

/-- The check of internal consistency of `ops`, if the write buffer was `w` before. -/
def intConsAux [DecidableEq ν] (w : κ → Option ν) : List (Op κ ν) → Bool
  | [] => true
  | .read k v :: os =>
    (match w k with
      | some v' => decide (v = v')
      | none => true) && intConsAux w os
  | .write k v :: os => intConsAux (Function.update w k (some v)) os

/--
Internal consistency: a read of a key after a write of that key in the same transaction returns
the value of the latest such write.
-/
def IntConsistent [DecidableEq ν] (t : Txn κ ν) : Prop :=
  intConsAux (fun _ => none) t.ops = true

instance [DecidableEq ν] (t : Txn κ ν) : Decidable t.IntConsistent :=
  inferInstanceAs (Decidable (_ = true))

@[simp] theorem lastWrite_nil (k : κ) : (nil : Txn κ ν).lastWrite k = none := rfl
@[simp] theorem extReads_nil : (nil : Txn κ ν).extReads = [] := rfl
@[simp] theorem intConsistent_nil [DecidableEq ν] : (nil : Txn κ ν).IntConsistent := rfl

theorem bufAux_isSome (w : κ → Option ν) (ops : List (Op κ ν)) (k : κ) :
    (bufAux w ops k).isSome ↔ (w k).isSome ∨ k ∈ ops.filterMap Op.writeKey? := by
  induction ops generalizing w with
  | nil => simp [bufAux]
  | cons o os ih =>
    cases o with
    | read k' v => simp [bufAux, ih, Op.writeKey?]
    | write k' v =>
      simp only [bufAux, ih, List.filterMap_cons, Op.writeKey?, List.mem_cons,
        Function.update_apply]
      by_cases h : k = k' <;> simp [h]

/-- A transaction has a last write of key `k` if and only if it writes `k`. -/
theorem lastWrite_isSome {t : Txn κ ν} {k : κ} : (t.lastWrite k).isSome ↔ t.Writes k := by
  simp [lastWrite, bufAux_isSome, Writes, writeKeys]

theorem lastWrite_eq_none {t : Txn κ ν} {k : κ} : t.lastWrite k = none ↔ ¬ t.Writes k := by
  rw [← lastWrite_isSome, Option.not_isSome_iff_eq_none]

theorem writes_of_lastWrite {t : Txn κ ν} {k : κ} {v : ν} (h : t.lastWrite k = some v) :
    t.Writes k :=
  lastWrite_isSome.mp (by simp [h])

/-- An external read of a transaction is an operation of the transaction. -/
theorem mem_ops_of_mem_extReads {T : Txn κ ν} {k : κ} {v : ν} (h : (k, v) ∈ T.extReads) :
    Op.read k v ∈ T.ops := by
  have key : ∀ (ops : List (Op κ ν)) (w : κ → Option ν),
      (k, v) ∈ Txn.extReadsAux w ops → Op.read k v ∈ ops := by
    intro ops
    induction ops with
    | nil => intro w h; exact absurd h List.not_mem_nil
    | cons o os ih =>
      intro w h
      cases o with
      | read k' v' =>
        rw [Txn.extReadsAux] at h
        split at h
        · exact List.mem_cons_of_mem _ (ih w h)
        · rcases List.mem_cons.mp h with h | h
          · cases h
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih w h)
      | write k' v' => exact List.mem_cons_of_mem _ (ih _ h)
  exact key T.ops _ h

/-- The last write of a key is an operation of the transaction. -/
theorem mem_ops_of_lastWrite {T : Txn κ ν} {k : κ} {v : ν} (h : T.lastWrite k = some v) :
    Op.write k v ∈ T.ops := by
  have key : ∀ (ops : List (Op κ ν)) (w : κ → Option ν),
      Txn.bufAux w ops k = some v → w k = some v ∨ Op.write k v ∈ ops := by
    intro ops
    induction ops with
    | nil => intro w h; exact Or.inl h
    | cons o os ih =>
      intro w h
      cases o with
      | read k' v' => exact (ih w h).imp_right (List.mem_cons_of_mem _)
      | write k' v' =>
        rcases ih _ h with h | h
        · rw [Function.update_apply] at h
          split at h
          · rename_i heq
            cases h
            subst heq
            exact Or.inr List.mem_cons_self
          · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
  exact (key T.ops _ h).resolve_left (by simp)

/-- A transaction has at most as many external reads as operations. -/
theorem length_extReads_le_size (T : Txn κ ν) : T.extReads.length ≤ T.size := by
  have h (w : κ → Option ν) (ops : List (Op κ ν)) :
      (Txn.extReadsAux w ops).length ≤ ops.length := by
    induction ops generalizing w with
    | nil => exact Nat.le_refl _
    | cons o ops ih =>
      cases o with
      | read k v =>
        unfold Txn.extReadsAux
        split
        · exact Nat.le_trans (ih w) (Nat.le_succ _)
        · exact Nat.succ_le_succ (ih w)
      | write k v => exact Nat.le_trans (ih _) (Nat.le_succ _)
  exact h _ _

/-- Each key that the transaction writes gives one version. -/
def writes (T : Txn ℕ ℕ) : Finset (ℕ × ℕ) :=
  (T.writeKeys.dedup.filterMap fun k => (T.lastWrite k).map fun v => (k, v)).toFinset

/-- A key and value form a version exactly when the last write of the key has that value. -/
theorem mem_writes {T : Txn ℕ ℕ} {x : ℕ × ℕ} :
    x ∈ writes T ↔ T.lastWrite x.1 = some x.2 := by
  obtain ⟨k, v⟩ := x
  simp only [writes, List.mem_toFinset, List.mem_filterMap, List.mem_dedup,
    Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, h, rfl, rfl⟩
    exact h
  · exact fun h => ⟨k, Txn.writes_of_lastWrite h, v, h, rfl, rfl⟩

/-- A list of reads gives a consistent transaction without writes. Each read is external. -/
theorem reads_spec {α : Type} (ks : List α) (key val : α → ℕ) :
    let T : Txn ℕ ℕ := ⟨ks.map fun k => .read (key k) (val k)⟩
    T.writeKeys = [] ∧ T.IntConsistent ∧ T.extReads = ks.map fun k => (key k, val k) := by
  simp only [Txn.writeKeys, Txn.IntConsistent, Txn.extReads]
  induction ks with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons k ks ih =>
    simp [Txn.intConsAux, Txn.extReadsAux, Op.writeKey?, ih.2.1, ih.2.2]

/-- Reads followed by one write give a consistent transaction. Each read is external.
The final operation gives the only written key and its value. -/
theorem read_write_spec [DecidableEq ν] (xs : List (κ × ν)) (k : κ) (r : ν) :
    let t : Txn κ ν := ⟨(xs.map fun p => .read p.1 p.2) ++ [.write k r]⟩
    t.writeKeys = [k] ∧ t.lastWrite k = some r ∧ t.IntConsistent ∧ t.extReads = xs := by
  simp only [Txn.writeKeys, Txn.lastWrite, Txn.IntConsistent, Txn.extReads]
  induction xs with
  | nil => simp [Op.writeKey?, Txn.bufAux, Txn.intConsAux, Txn.extReadsAux]
  | cons p xs ih =>
    exact ⟨ih.1, ih.2.1, ih.2.2.1, congrArg (p :: ·) ih.2.2.2⟩

end Txn

end IsolationMonitoring
