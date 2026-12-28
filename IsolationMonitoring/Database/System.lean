module

public import IsolationMonitoring.Database.Serial
public import IsolationMonitoring.Model.Stream
public import IsolationMonitoring.Isolation.Hierarchy
public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# Database systems

A database system is a labelled transition system. A label is an arrival: one committed
transaction of one session, with the values that the client saw. The labels are the only data
that a black-box checker gets.

## Main definitions

* `Database κ ν`: a database system. It uses `Cslib.LTS`.
* `Database.Trace D l`: the list of arrivals `l` is a trace of `D` from the initial state.
* `Database.Provides D I`: each differentiated trace of `D` gives a history that is consistent
  for level `I`.
* `serialLts κ ν`, `serialDb κ ν`: the serial database. Its state is a store. It runs each
  transaction as one atomic step.
* `History.idsFrom H l`: the identifiers that the arrivals `l` get, in arrival order.

## Main statements

* `History.idsFrom_append`, `History.map_sid_idsFrom`, `History.map_txn_idsFrom`: the identifiers of
  a joined list of arrivals, their session indices, and their transactions.
* `History.so_idsFrom`: the arrival order agrees with the session order.
* `serialDb_mtr_iff`: the traces of the serial database are the serial executions.
* `serialDb_provides_ser`: the serial database provides Serializability.
-/

@[expose] public section

namespace IsolationMonitoring

open Cslib

variable {κ ν : Type}

/-- A database system: a labelled transition system whose labels are arrivals. -/
structure Database (κ ν : Type) where
  /-- The internal states. A checker does not see them. -/
  State : Type
  /-- The initial state. -/
  init : State
  /-- The transitions. -/
  lts : LTS State (Arrival κ ν)

namespace History

variable {H : History κ ν} {t a b : TxnId}

/-- The identifiers that the arrivals get, in arrival order, if the history before is `H`. -/
def idsFrom (H : History κ ν) : List (Arrival κ ν) → List TxnId
  | [] => []
  | x :: l => H.nextId x.sid :: idsFrom (H.add x) l

theorem mem_foldl_add (H : History κ ν) (l : List (Arrival κ ν)) :
    t ∈ l.foldl add H ↔ t ∈ H ∨ t ∈ H.idsFrom l := by
  induction l generalizing H with
  | nil => simp [idsFrom]
  | cons x l ih => simp only [List.foldl_cons, ih, idsFrom, List.mem_cons, add, mem_push, or_assoc]

theorem notMem_of_mem_idsFrom (H : History κ ν) (l : List (Arrival κ ν))
    (h : t ∈ H.idsFrom l) : t ∉ H := by
  induction l generalizing H with
  | nil => simp [idsFrom] at h
  | cons x l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact nextId_notMem H _
    · exact fun ht => ih _ h (mem_of_le (le_add H x) ht)

theorem nextId_notMem_idsFrom (H : History κ ν) (x : Arrival κ ν) (l : List (Arrival κ ν)) :
    H.nextId x.sid ∉ (H.add x).idsFrom l :=
  fun h => notMem_of_mem_idsFrom _ l h (mem_push.mpr (Or.inr rfl))

theorem nodup_idsFrom (H : History κ ν) (l : List (Arrival κ ν)) : (H.idsFrom l).Nodup := by
  induction l generalizing H with
  | nil => exact List.nodup_nil
  | cons x l ih => exact List.nodup_cons.mpr ⟨nextId_notMem_idsFrom H x l, ih _⟩

theorem map_txn_idsFrom (H : History κ ν) (l : List (Arrival κ ν)) :
    (H.idsFrom l).map (l.foldl add H).txn = l.map Arrival.txn := by
  induction l generalizing H with
  | nil => rfl
  | cons x l ih =>
    have hmem : H.nextId x.sid ∈ H.add x := mem_push.mpr (Or.inr rfl)
    simp only [idsFrom, List.map_cons, List.foldl_cons, ih, List.cons.injEq, and_true]
    rw [txn_of_le (le_foldl_add _ _) hmem]
    exact txn_push_nextId H _ _

/-- The arrival order agrees with the session order. -/
theorem so_idsFrom (H : History κ ν) (l : List (Arrival κ ν))
    (hso : (l.foldl add H).so a b) (hb : b ∈ H.idsFrom l) :
    a ∈ H ∨ ltOf (H.idsFrom l) a b := by
  induction l generalizing H with
  | nil => simp [idsFrom] at hb
  | cons x l ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · left
      have h₁ : a.sid = x.sid := hso.1
      have h₂ : a.idx < (H.session x.sid).length := hso.2.1
      rw [mem_def, h₁]
      exact h₂
    · have hn := nextId_notMem_idsFrom H x l
      rcases ih (H.add x) hso hb with h | h
      · rcases mem_push.mp h with h | rfl
        · exact Or.inl h
        · exact Or.inr (ltOf_cons_self hn hb)
      · exact Or.inr (ltOf_cons_of_ltOf hn h)

theorem idsFrom_append (H : History κ ν) (l₁ l₂ : List (Arrival κ ν)) :
    H.idsFrom (l₁ ++ l₂) = H.idsFrom l₁ ++ (l₁.foldl add H).idsFrom l₂ := by
  induction l₁ generalizing H with
  | nil => rfl
  | cons a l₁ ih => simp only [List.cons_append, idsFrom, ih, List.foldl_cons]

theorem map_sid_idsFrom (H : History κ ν) (l : List (Arrival κ ν)) :
    (H.idsFrom l).map TxnId.sid = l.map Arrival.sid := by
  induction l generalizing H with
  | nil => rfl
  | cons a l ih => simp only [idsFrom, List.map_cons, ih, nextId]

end History

variable [DecidableEq κ] [DecidableEq ν]

namespace Database

variable {D : Database κ ν} {I J : Level}

/-- The list of arrivals `l` is a trace of `D` from the initial state. -/
def Trace (D : Database κ ν) (l : List (Arrival κ ν)) : Prop := ∃ s, D.lts.MTr D.init l s

/--
The database provides level `I`: each differentiated trace gives a history that is well-formed
and satisfies `I`.
-/
def Provides (D : Database κ ν) (I : Level) : Prop :=
  ∀ l, D.Trace l → (History.ofTrace l).Differentiated → (History.ofTrace l).Consistent I

/-- A database that provides a level provides each weaker level. -/
theorem Provides.mono (h : I ≤ J) (hp : D.Provides J) : D.Provides I :=
  fun l hl hd => History.Consistent.mono h (hp l hl hd)

end Database

/-- The transitions of the serial database: one transaction is one atomic step. -/
def serialLts (κ ν : Type) [DecidableEq κ] [DecidableEq ν] : LTS (Store κ ν) (Arrival κ ν) :=
  ⟨fun σ x σ' => x.txn.exec σ = some σ'⟩

/-- The serial database: the state is a store, and a transaction is one atomic step. -/
def serialDb (κ ν : Type) [DecidableEq κ] [DecidableEq ν] : Database κ ν where
  State := Store κ ν
  init := Store.empty
  lts := serialLts κ ν

/-- The traces of the serial database are the serial executions. -/
theorem serialDb_mtr_iff {σ σ' : Store κ ν} {l : List (Arrival κ ν)} :
    (serialLts κ ν).MTr σ l σ' ↔ execAll σ (l.map Arrival.txn) = some σ' := by
  induction l generalizing σ with
  | nil => simp [execAll]
  | cons x l ih =>
    rw [LTS.MTr.cons_iff]
    simp only [List.map_cons, execAll, Option.bind_eq_some_iff, serialLts]
    constructor
    · rintro ⟨s, hs, hm⟩
      exact ⟨s, hs, ih.mp hm⟩
    · rintro ⟨s, hs, hm⟩
      exact ⟨s, hs, ih.mpr hm⟩

/-- The serial database provides Serializability. -/
theorem serialDb_provides_ser : (serialDb κ ν).Provides .ser := by
  rintro l ⟨σ', hσ'⟩ hd
  refine (History.serializable_iff hd).mp ⟨History.idsFrom ∅ l, ?_, ?_, ?_⟩
  · refine (List.perm_ext_iff_of_nodup (History.nodup_idsFrom _ _) (History.nodup_ids _)).mpr
      fun t => ?_
    rw [History.mem_ids, History.ofTrace, History.mem_foldl_add]
    simp
  · intro a b hab
    have hb : b ∈ History.idsFrom ∅ l := by
      have := (History.mem_foldl_add ∅ l).mp (History.so.mem_right hab)
      simpa using this
    rcases History.so_idsFrom ∅ l hab hb with h | h
    · exact absurd h (History.notMem_empty a)
    · exact h
  · have h := serialDb_mtr_iff.mp hσ'
    rw [History.ofTrace, History.map_txn_idsFrom]
    exact Option.isSome_iff_exists.mpr ⟨σ', h⟩

end IsolationMonitoring
