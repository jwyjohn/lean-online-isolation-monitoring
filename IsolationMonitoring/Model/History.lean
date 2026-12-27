module

public import IsolationMonitoring.Model.Txn
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Range

/-!
# Histories

A history is the record that the clients of a database see. It is a list of sessions. A session
is a list of committed transactions in the order in which one client ran them.

## Main definitions

* `TxnId`: a transaction identifier. It is the pair of the session index and the position in the
  session. The identifier of a transaction does not change when the history grows. Online
  checking depends on this property.
* `History κ ν`: a history.
* `History.session H s`: the transactions of session `s`. It is `[]` if `s` is not a session.
* `History.txn H t`: the transaction with identifier `t`. It is the empty transaction if `t` is
  not in the history.
* `t ∈ H`: the identifier `t` is in the history.
* `History.so`: the session order.
* `History.ids`: the list of all identifiers.
* `History.push`: add one transaction to the end of one session.
* `H₁ ≤ H₂`: `H₁` is a prefix of `H₂`. Each session of `H₁` is a prefix of the same session
  of `H₂`.
* `History.numSessions`, `History.numTxns`, `History.numOps`: the size parameters.
-/

@[expose] public section

namespace IsolationMonitoring

/-- A transaction identifier: the session index and the position in the session. -/
structure TxnId where
  /-- The session index. -/
  sid : ℕ
  /-- The position in the session. -/
  idx : ℕ
deriving DecidableEq, Repr

/-- A history: a list of sessions. Each session is a list of transactions. -/
structure History (κ ν : Type) where
  /-- The sessions. -/
  sessions : List (List (Txn κ ν))
deriving DecidableEq, Repr

/-- Add `a` to the end of the list with index `s`. Add empty lists if `s` is not an index. -/
def pushAt {α : Type} : List (List α) → ℕ → α → List (List α)
  | [], 0, a => [[a]]
  | [], s + 1, a => [] :: pushAt [] s a
  | l :: ls, 0, a => (l ++ [a]) :: ls
  | l :: ls, s + 1, a => l :: pushAt ls s a

theorem getD_pushAt {α : Type} (L : List (List α)) (s : ℕ) (a : α) (s' : ℕ) :
    (pushAt L s a).getD s' [] = if s' = s then L.getD s [] ++ [a] else L.getD s' [] := by
  induction s generalizing L s' with
  | zero =>
    cases L <;> cases s' <;> simp [pushAt]
  | succ s ih =>
    cases L <;> cases s' <;>
      simp [pushAt, -List.getD_eq_getElem?_getD, List.getD_cons_zero, List.getD_cons_succ, ih]

namespace History

variable {κ ν : Type} {H H₁ H₂ H₃ : History κ ν} {t a b : TxnId}

/-- The history with no session. -/
def empty : History κ ν := ⟨[]⟩

instance : EmptyCollection (History κ ν) := ⟨empty⟩
instance : Inhabited (History κ ν) := ⟨empty⟩

/-- The transactions of session `s`. -/
def session (H : History κ ν) (s : ℕ) : List (Txn κ ν) := H.sessions.getD s []

/-- The transaction with identifier `t`. -/
def txn (H : History κ ν) (t : TxnId) : Txn κ ν := (H.session t.sid).getD t.idx Txn.nil

instance : Membership TxnId (History κ ν) := ⟨fun H t => t.idx < (H.session t.sid).length⟩

theorem mem_def : t ∈ H ↔ t.idx < (H.session t.sid).length := Iff.rfl

instance (t : TxnId) (H : History κ ν) : Decidable (t ∈ H) :=
  inferInstanceAs (Decidable (_ < _))

@[simp] theorem session_empty (s : ℕ) : (∅ : History κ ν).session s = [] := rfl

@[simp] theorem notMem_empty (t : TxnId) : t ∉ (∅ : History κ ν) := by
  simp [mem_def]

theorem session_eq_nil_of_le (h : H.sessions.length ≤ a.sid) : H.session a.sid = [] :=
  List.getD_eq_default _ _ h

theorem sid_lt_of_mem (h : t ∈ H) : t.sid < H.sessions.length := by
  by_contra hlt
  rw [mem_def, session_eq_nil_of_le (Nat.le_of_not_lt hlt)] at h
  exact Nat.not_lt_zero _ h

/-- A transaction that is not in the history is the empty transaction. -/
theorem txn_of_notMem (h : t ∉ H) : H.txn t = Txn.nil :=
  List.getD_eq_default _ _ (Nat.le_of_not_lt h)

/-! ### Session order -/

/-- The session order: `a` and `b` are in the same session and `a` is before `b`. -/
def so (H : History κ ν) (a b : TxnId) : Prop := a.sid = b.sid ∧ a.idx < b.idx ∧ b ∈ H

instance (H : History κ ν) : DecidableRel H.so :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem so.mem_right (h : H.so a b) : b ∈ H := h.2.2

theorem so.mem_left (h : H.so a b) : a ∈ H := by
  have hb := h.2.2
  rw [mem_def] at hb ⊢
  rw [h.1]
  exact Nat.lt_trans h.2.1 hb

theorem so_trans {c : TxnId} (hab : H.so a b) (hbc : H.so b c) : H.so a c :=
  ⟨hab.1.trans hbc.1, Nat.lt_trans hab.2.1 hbc.2.1, hbc.2.2⟩

theorem so_irrefl (a : TxnId) : ¬ H.so a a := fun h => Nat.lt_irrefl _ h.2.1

/-! ### The list of identifiers -/

/-- The identifiers of the history: session by session, in session order. -/
def ids (H : History κ ν) : List TxnId :=
  (List.range H.sessions.length).flatMap fun s =>
    (List.range (H.session s).length).map (TxnId.mk s)

@[simp]
theorem mem_ids : t ∈ H.ids ↔ t ∈ H := by
  obtain ⟨s, i⟩ := t
  simp only [ids, List.mem_flatMap, List.mem_range, List.mem_map, TxnId.mk.injEq, mem_def]
  constructor
  · rintro ⟨s', -, i', hi', rfl, rfl⟩
    exact hi'
  · intro h
    exact ⟨s, sid_lt_of_mem (t := ⟨s, i⟩) h, i, h, rfl, rfl⟩

theorem nodup_ids (H : History κ ν) : H.ids.Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun s _ => ?_, ?_⟩
  · exact List.Nodup.map (fun i j h => by injection h) List.nodup_range
  · refine List.Nodup.pairwise_of_forall_ne List.nodup_range fun s _ s' _ hne => ?_
    intro x hx hx'
    simp only [List.mem_map, List.mem_range] at hx hx'
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, h⟩ := hx'
    injection h with h₁
    exact hne h₁.symm

/-! ### Size parameters -/

/-- The number of sessions. -/
def numSessions (H : History κ ν) : ℕ := H.sessions.length

/-- The number of transactions. -/
def numTxns (H : History κ ν) : ℕ := (H.sessions.map List.length).sum

/-- The number of operations. -/
def numOps (H : History κ ν) : ℕ := (H.sessions.map fun L => (L.map Txn.size).sum).sum

/-! ### Growth of a history -/

/-- Add the transaction `T` to the end of session `s`. -/
def push (H : History κ ν) (s : ℕ) (T : Txn κ ν) : History κ ν := ⟨pushAt H.sessions s T⟩

theorem session_push (H : History κ ν) (s : ℕ) (T : Txn κ ν) (s' : ℕ) :
    (H.push s T).session s' = if s' = s then H.session s ++ [T] else H.session s' :=
  getD_pushAt _ _ _ _

/-- The identifier that `H.push s T` gives to the new transaction. -/
def nextId (H : History κ ν) (s : ℕ) : TxnId := ⟨s, (H.session s).length⟩

theorem nextId_notMem (H : History κ ν) (s : ℕ) : H.nextId s ∉ H := Nat.lt_irrefl _

theorem mem_push {s : ℕ} {T : Txn κ ν} : t ∈ H.push s T ↔ t ∈ H ∨ t = H.nextId s := by
  obtain ⟨s', i⟩ := t
  simp only [mem_def, session_push, nextId, TxnId.mk.injEq]
  by_cases h : s' = s
  · subst h
    simp only [ite_true, List.length_append, List.length_singleton, true_and]
    omega
  · simp [h]

theorem txn_push_nextId (H : History κ ν) (s : ℕ) (T : Txn κ ν) :
    (H.push s T).txn (H.nextId s) = T := by
  simp [txn, session_push, nextId]

theorem txn_push_of_mem (s : ℕ) (T : Txn κ ν) (h : t ∈ H) : (H.push s T).txn t = H.txn t := by
  simp only [txn, session_push]
  split
  · rename_i heq
    rw [List.getD_append _ _ _ _ (heq ▸ h), heq]
  · rfl

/-! ### The prefix order -/

/-- `H₁ ≤ H₂`: each session of `H₁` is a prefix of the same session of `H₂`. -/
instance : LE (History κ ν) := ⟨fun H₁ H₂ => ∀ s, H₁.session s <+: H₂.session s⟩

theorem le_def : H₁ ≤ H₂ ↔ ∀ s, H₁.session s <+: H₂.session s := Iff.rfl

theorem le_refl (H : History κ ν) : H ≤ H := fun _ => List.prefix_refl _

theorem le_trans (h₁ : H₁ ≤ H₂) (h₂ : H₂ ≤ H₃) : H₁ ≤ H₃ := fun s => (h₁ s).trans (h₂ s)

theorem empty_le (H : History κ ν) : (∅ : History κ ν) ≤ H := fun _ => List.nil_prefix

theorem le_push (H : History κ ν) (s : ℕ) (T : Txn κ ν) : H ≤ H.push s T := by
  intro s'
  rw [session_push]
  split
  · rename_i heq
    exact heq ▸ List.prefix_append _ _
  · exact List.prefix_refl _

theorem mem_of_le (h : H₁ ≤ H₂) (ht : t ∈ H₁) : t ∈ H₂ :=
  Nat.lt_of_lt_of_le ht (h t.sid).length_le

theorem txn_of_le (h : H₁ ≤ H₂) (ht : t ∈ H₁) : H₂.txn t = H₁.txn t := by
  obtain ⟨r, hr⟩ := h t.sid
  simp only [txn, ← hr]
  exact List.getD_append _ _ _ _ ht

theorem so_of_le (h : H₁ ≤ H₂) (hab : H₁.so a b) : H₂.so a b :=
  ⟨hab.1, hab.2.1, mem_of_le h hab.2.2⟩

end History

end IsolationMonitoring
