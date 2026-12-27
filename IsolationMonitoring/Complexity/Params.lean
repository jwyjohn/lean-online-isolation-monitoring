module

public import IsolationMonitoring.Model.Stream
public import Mathlib.Data.List.Dedup

/-!
# Size parameters

Complexity bounds for isolation checking use more than one size parameter. This file gives the
parameters of a history and their behaviour when the history grows.

## Main definitions

* `History.keys H`: the keys of the history, each one time.
* `History.numKeys H`: the number of keys.
* `Params`: the size parameters `ops` (`n`), `txns`, `sessions` (`k`), `keys`.
* `History.params H`: the parameters of a history.
* `Params.ofTrace l`: the parameters of the history of a list of arrivals.

## Main statements

* `History.numTxns_push`, `History.numOps_push`, `History.numSessions_push`: the parameters
  after one new transaction.
* `History.numTxns_ofTrace`: a history from `m` arrivals has `m` transactions.
* `History.numOps_ofTrace`: the number of operations is the sum of the transaction sizes.
* `History.numSessions_ofTrace_le`: if each session index is less than `k`, the history has at
  most `k` sessions.
* `History.numKeys_le_numOps`: the number of keys is at most the number of operations.
-/

@[expose] public section

namespace IsolationMonitoring

/-- The sum of a size function on the lists after `pushAt`. -/
theorem sum_map_pushAt {α : Type} (f : List α → ℕ) (g : α → ℕ) (h₀ : f [] = 0)
    (h₁ : ∀ l a, f (l ++ [a]) = f l + g a) (L : List (List α)) (s : ℕ) (a : α) :
    ((pushAt L s a).map f).sum = (L.map f).sum + g a := by
  induction s generalizing L with
  | zero =>
    cases L with
    | nil =>
      have h := h₁ [] a
      rw [List.nil_append, h₀, Nat.zero_add] at h
      simp [pushAt, h]
    | cons l ls =>
      simp only [pushAt, List.map_cons, List.sum_cons, h₁]
      omega
  | succ s ih =>
    cases L with
    | nil =>
      have h := ih []
      simp only [List.map_nil, List.sum_nil, Nat.zero_add] at h
      simp [pushAt, h₀, h]
    | cons l ls =>
      simp only [pushAt, List.map_cons, List.sum_cons, ih]
      omega

theorem length_pushAt {α : Type} (L : List (List α)) (s : ℕ) (a : α) :
    (pushAt L s a).length = max L.length (s + 1) := by
  induction s generalizing L with
  | zero => cases L <;> simp [pushAt]
  | succ s ih =>
    cases L with
    | nil =>
      have h := ih []
      simp only [List.length_nil] at h
      simp only [pushAt, List.length_cons, h, List.length_nil]
      omega
    | cons l ls =>
      simp only [pushAt, List.length_cons, ih]
      omega

namespace History

variable {κ ν : Type}

/-- One new transaction adds 1 to the number of transactions. -/
theorem numTxns_push (H : History κ ν) (s : ℕ) (T : Txn κ ν) :
    (H.push s T).numTxns = H.numTxns + 1 :=
  sum_map_pushAt List.length (fun _ => 1) rfl (fun l a => by simp) _ _ _

/-- One new transaction adds its size to the number of operations. -/
theorem numOps_push (H : History κ ν) (s : ℕ) (T : Txn κ ν) :
    (H.push s T).numOps = H.numOps + T.size :=
  sum_map_pushAt (fun L => (L.map Txn.size).sum) Txn.size rfl (fun l a => by simp) _ _ _

/-- The number of sessions after one new transaction. -/
theorem numSessions_push (H : History κ ν) (s : ℕ) (T : Txn κ ν) :
    (H.push s T).numSessions = max H.numSessions (s + 1) :=
  length_pushAt _ _ _

/-- A history from `m` arrivals has `m` transactions. -/
theorem numTxns_ofTrace (l : List (Arrival κ ν)) : (ofTrace l).numTxns = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih => rw [ofTrace_concat, add, numTxns_push, ih, List.length_append,
      List.length_singleton]

/-- The number of operations is the sum of the transaction sizes. -/
theorem numOps_ofTrace (l : List (Arrival κ ν)) :
    (ofTrace l).numOps = (l.map fun a => a.txn.size).sum := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [ofTrace_concat, add, numOps_push, ih, List.map_append, List.sum_append]
    simp

/-- If each session index is less than `k`, the history has at most `k` sessions. -/
theorem numSessions_ofTrace_le (l : List (Arrival κ ν)) (k : ℕ) (h : ∀ a ∈ l, a.sid < k) :
    (ofTrace l).numSessions ≤ k := by
  induction l using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton l a ih =>
    rw [ofTrace_concat, add, numSessions_push]
    have h₁ := ih fun b hb => h b (List.mem_append_left _ hb)
    have h₂ := h a (by simp)
    omega

variable [DecidableEq κ]

/-- The keys of all operations, in the order of the sessions. A key can occur many times. -/
def allKeys (H : History κ ν) : List κ :=
  H.sessions.flatMap fun L => L.flatMap fun T => T.ops.map Op.key

/-- The keys of the history, each one time. -/
def keys (H : History κ ν) : List κ := H.allKeys.dedup

/-- The number of keys. -/
def numKeys (H : History κ ν) : ℕ := H.keys.length

omit [DecidableEq κ] in
theorem length_allKeys (H : History κ ν) : H.allKeys.length = H.numOps := by
  simp only [allKeys, numOps, List.length_flatMap, List.length_map]
  rfl

/-- The number of keys is at most the number of operations. -/
theorem numKeys_le_numOps (H : History κ ν) : H.numKeys ≤ H.numOps := by
  rw [← length_allKeys]
  exact (List.dedup_sublist _).length_le

end History

/-- The size parameters of a history. -/
structure Params where
  /-- The number of operations (`n`). -/
  ops : ℕ
  /-- The number of transactions. -/
  txns : ℕ
  /-- The number of sessions (`k`). -/
  sessions : ℕ
  /-- The number of keys. -/
  keys : ℕ
deriving DecidableEq, Repr

variable {κ ν : Type} [DecidableEq κ]

/-- The parameters of a history. -/
def History.params (H : History κ ν) : Params :=
  ⟨H.numOps, H.numTxns, H.numSessions, H.numKeys⟩

/-- The parameters of the history of a list of arrivals. -/
def Params.ofTrace (l : List (Arrival κ ν)) : Params := (History.ofTrace l).params

@[simp] theorem Params.ofTrace_txns (l : List (Arrival κ ν)) :
    (Params.ofTrace l).txns = l.length := History.numTxns_ofTrace l

theorem Params.ofTrace_keys_le (l : List (Arrival κ ν)) :
    (Params.ofTrace l).keys ≤ (Params.ofTrace l).ops := History.numKeys_le_numOps _

end IsolationMonitoring
