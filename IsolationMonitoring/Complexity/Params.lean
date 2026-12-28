module

public import IsolationMonitoring.Model.Stream
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.Finset.Prod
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
* `SingleSession.KeysBelow K l` bounds each key of a trace of natural numbers.
* `SingleSession.inputOps l` lists the operations in arrival order.

## Main statements

* `History.numTxns_push`, `History.numOps_push`, `History.numSessions_push`: the parameters
  after one new transaction.
* `History.numTxns_ofTrace`: a history from `m` arrivals has `m` transactions.
* `History.numOps_ofTrace`: the number of operations is the sum of the transaction sizes.
* `History.numSessions_ofTrace_le`: if each session index is less than `k`, the history has at
  most `k` sessions.
* `History.numSessions_ofTrace_le_append`: each prefix has at most as many sessions as the input.
* `History.numKeys_le_numOps`: the number of keys is at most the number of operations.
* `History.card_ids_product`: a table with a row for each transaction and `k` columns has
  `l.length * k` entries.
* `History.mem_allKeys_ofTrace`: a key occurs in the history if and only if it occurs in an arrival.
* `History.writeKey_mem_keys`: a key that an arrival writes is a key of the history.
* `Params.ops_append`: the number of operations of `l₁ ++ l₂`.
* `SingleSession.exists_keysBelow`: for each trace, some `K` bounds all keys.
* `SingleSession.length_inputOps` gives the number of operations in the list.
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

/-- One more arrival does not decrease the number of sessions. -/
theorem numSessions_ofTrace_le_concat (l : List (Arrival κ ν)) (a : Arrival κ ν) :
    (ofTrace l).numSessions ≤ (ofTrace (l ++ [a])).numSessions := by
  rw [ofTrace_concat, add, numSessions_push]
  exact Nat.le_max_left _ _

/-- A prefix of the input does not have more sessions than the input. -/
theorem numSessions_ofTrace_le_append (l l' : List (Arrival κ ν)) :
    (ofTrace l).numSessions ≤ (ofTrace (l ++ l')).numSessions := by
  induction l' using List.reverseRecOn with
  | nil => simp
  | append_singleton l' a ih =>
    rw [← List.append_assoc]
    exact ih.trans (numSessions_ofTrace_le_concat _ _)

/-- A table with a row for each transaction of `l` and `k` columns has `l.length * k` entries. -/
theorem card_ids_product (l : List (Arrival κ ν)) (k : ℕ) :
    ((ofTrace l).ids.toFinset ×ˢ Finset.range k).card = l.length * k := by
  rw [Finset.card_product, List.toFinset_card_of_nodup (nodup_ids _), length_ids, numTxns_ofTrace,
    Finset.card_range]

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

omit [DecidableEq κ] in
/-- A key occurs in the history if and only if it occurs in an arrival. -/
theorem mem_allKeys_ofTrace {l : List (Arrival κ ν)} {k : κ} :
    k ∈ (ofTrace l).allKeys ↔ ∃ a ∈ l, k ∈ a.txn.ops.map Op.key := by
  have h : ∀ T, T ∈ (ofTrace l).sessions.flatten ↔ ∃ a ∈ l, T = a.txn := by
    intro T
    induction l using List.reverseRecOn with
    | nil => simp [ofTrace, EmptyCollection.emptyCollection, empty]
    | append_singleton l a ih =>
      rw [ofTrace_concat, add, push, mem_flatten_pushAt, ih]
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
  have e : (ofTrace l).allKeys =
      (ofTrace l).sessions.flatten.flatMap fun T => T.ops.map Op.key := by
    rw [List.flatten_eq_flatMap, List.flatMap_assoc]
    rfl
  simp [e, h]

/-- A key that an arrival writes is a key of the history. -/
theorem writeKey_mem_keys {l : List (Arrival κ ν)} {a : Arrival κ ν} (ha : a ∈ l) {x : κ}
    (hx : x ∈ a.txn.writeKeys) : x ∈ (ofTrace l).keys := by
  obtain ⟨o, ho, hox⟩ := List.mem_filterMap.mp hx
  refine List.mem_dedup.mpr (mem_allKeys_ofTrace.mpr ⟨a, ha, List.mem_map.mpr ⟨o, ho, ?_⟩⟩)
  cases o with
  | read k v => exact absurd hox (by simp [Op.writeKey?])
  | write k v => simpa [Op.writeKey?] using hox

end History

/-- The size parameters of a history. -/
structure Params where
  /-- The number of operations (`n`). -/
  ops : ℕ
  /-- The number of transactions. -/
  txns : ℕ
  /-- The length of the session list, including empty sessions (`k`). -/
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

/-- The number of operations of `l₁ ++ l₂` is the number of operations of `l₁` plus the sizes of
the transactions of `l₂`. -/
theorem Params.ops_append (l₁ l₂ : List (Arrival ℕ ℕ)) : (Params.ofTrace (l₁ ++ l₂)).ops =
    (Params.ofTrace l₁).ops + (l₂.map fun a => a.txn.size).sum := by
  change (History.ofTrace (l₁ ++ l₂)).numOps = (History.ofTrace l₁).numOps + _
  rw [History.numOps_ofTrace, History.numOps_ofTrace, List.map_append, List.sum_append]

namespace SingleSession

open History

/-- Each key of the input is less than `K`. The range is the same for all inputs. -/
def KeysBelow (K : ℕ) (l : List (Arrival ℕ ℕ)) : Prop := ∀ a ∈ l, ∀ o ∈ a.txn.ops, o.key < K

/-- The operations of the input, in arrival order. -/
def inputOps (l : List (Arrival ℕ ℕ)) : List (Op ℕ ℕ) := l.flatMap fun a => a.txn.ops

/-- For each input, a number `K` exists such that the keys are below `K`. -/
theorem exists_keysBelow (l : List (Arrival ℕ ℕ)) : ∃ K, KeysBelow K l :=
  ⟨((inputOps l).map Op.key).sum + 1, fun a ha _ ho => Nat.lt_succ_of_le (List.le_sum_of_mem
    (List.mem_map_of_mem (f := Op.key) (List.mem_flatMap.mpr ⟨a, ha, ho⟩)))⟩

/-- The number of operations of the input. -/
theorem length_inputOps (l : List (Arrival ℕ ℕ)) :
    (inputOps l).length = (Params.ofTrace l).ops := by
  refine Eq.trans ?_ (numOps_ofTrace l).symm
  simp [inputOps, List.length_flatMap, Txn.size]

end SingleSession

end IsolationMonitoring
