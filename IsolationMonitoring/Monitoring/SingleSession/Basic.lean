module

public import IsolationMonitoring.Database.System
public import IsolationMonitoring.Monitoring.Trace
public import IsolationMonitoring.Targets

/-!
# Inputs with one session

In an input with one session, the session order is a total order on the transactions of the
history. Each commit order contains the session order. Thus, on the transactions of the history,
each commit order is the arrival order. This file shows two results.

1. The levels from Read Atomic to Serializability are equivalent. This result holds for each
   input with one session.
2. The history satisfies these levels if and only if the serial execution in arrival order is
   possible. This result needs a differentiated and well-formed history, for example the history
   of a clean input. The condition is necessary: a level ignores a read with no writer, but the
   serial execution fails at this read.

## Main definitions

* `SingleSession l`: all arrivals of `l` have the same session index.
* `SingleSession.arrivalOrder l`: the identifiers that the arrivals of `l` get, in arrival order.
* `SingleSession.OneSessionAnyKeys l`: the input `l` is writer-first and has one session. The
  number of keys has no bound.

## Main statements

* `ltOf_arrivalOrder_iff`: with one session, the arrival order is the session order.
* `sat_ra_iff_sat_ser`: with one session, RA and SER are equivalent.
* `sat_iff_sat`: with one session, all levels from RA to SER are equivalent. This statement
  does not need a clean input.
* `sat_iff_sat_of_clean`: the same statement for clean inputs.
* `sat_iff_execAll`: let the history be differentiated and well-formed. With one session, the
  history satisfies a level from RA to SER if and only if the serial execution in arrival order is
  possible.
* `sat_ra_iff_execAll_of_clean`: the same statement for RA and clean inputs.
-/

@[expose] public section

namespace IsolationMonitoring

open History

/-- All arrivals of the input have the same session index. -/
def SingleSession {κ ν : Type} (l : List (Arrival κ ν)) : Prop := ∃ s, ∀ a ∈ l, a.sid = s

namespace SingleSession

/-! ### General lemmas

These lemmas do not depend on the number of sessions.
-/

/-- Serializability is the strongest level. -/
theorem le_ser (I : Level) : I ≤ .ser := by cases I <;> decide

section General

variable {κ ν : Type} {l : List (Arrival κ ν)} {a b t : TxnId}

/-- The identifiers that the arrivals get, in arrival order. -/
def arrivalOrder (l : List (Arrival κ ν)) : List TxnId := idsFrom ∅ l

/-- The arrival order contains the transactions of the history and no other identifier. -/
theorem mem_arrivalOrder : t ∈ arrivalOrder l ↔ t ∈ ofTrace l := by
  rw [ofTrace, mem_foldl_add]
  simp [arrivalOrder]

/-- The arrival order contains each transaction of the history one time. -/
theorem arrivalOrder_perm (l : List (Arrival κ ν)) : (arrivalOrder l).Perm (ofTrace l).ids :=
  (List.perm_ext_iff_of_nodup (nodup_idsFrom _ _) (nodup_ids _)).mpr fun _ =>
    mem_arrivalOrder.trans mem_ids.symm

/-- The transactions of the arrival order are the transactions of the input. -/
theorem map_txn_arrivalOrder (l : List (Arrival κ ν)) :
    (arrivalOrder l).map (ofTrace l).txn = l.map Arrival.txn := map_txn_idsFrom ∅ l

/-- The arrival order contains the session order. -/
theorem ltOf_arrivalOrder_of_so (h : (ofTrace l).so a b) : ltOf (arrivalOrder l) a b := by
  rcases so_idsFrom ∅ l h (mem_arrivalOrder.mpr (so.mem_right h)) with h' | h'
  · exact absurd h' (notMem_empty a)
  · exact h'

variable [DecidableEq κ] {T : Txn κ ν} {k : κ} {v : ν}

/-- An external read of a transaction is an operation of the transaction. -/
theorem mem_ops_of_mem_extReads (h : (k, v) ∈ T.extReads) : Op.read k v ∈ T.ops := by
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
theorem mem_ops_of_lastWrite (h : T.lastWrite k = some v) : Op.write k v ∈ T.ops := by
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

/-- The value of a key after some transactions is the last write, or the value before. -/
theorem applyAll_eq_or (σ : Store κ ν) (L : List (Txn κ ν)) (k : κ) :
    applyAll σ L k = (applyAll Store.empty L k).or (σ k) := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L T ih =>
    rw [applyAll_append, applyAll_append]
    change (T.lastWrite k).or (applyAll σ L k) =
      ((T.lastWrite k).or (applyAll Store.empty L k)).or (σ k)
    rw [ih, Option.or_assoc]

/-- The result of a serial execution is the store after the last writes. -/
theorem eq_applyAll_of_execAll [DecidableEq ν] {σ σ' : Store κ ν} {L : List (Txn κ ν)}
    (h : execAll σ L = some σ') : σ' = applyAll σ L := by
  induction L generalizing σ with
  | nil => exact (Option.some.inj h).symm
  | cons T L ih =>
    rw [execAll, Option.bind_eq_some_iff] at h
    obtain ⟨σ₁, h₁, h₂⟩ := h
    rw [ih h₂, Txn.exec_eq_apply h₁]
    rfl

/-- The relation "distinguishable" is symmetric. -/
theorem distinguishable_symm [DecidableEq ν] {I : Level} {A : List (Arrival κ ν) → Prop}
    {l₁ l₂ : List (Arrival κ ν)} (h : OnlineChecker.Distinguishable I A l₁ l₂) :
    OnlineChecker.Distinguishable I A l₂ l₁ := by
  obtain ⟨w, h₁, h₂, hne⟩ := h
  exact ⟨w, h₂, h₁, fun h => hne h.symm⟩

end General

/-! ### The arrival order is the session order -/

variable {κ ν : Type} {l : List (Arrival κ ν)} {a b : TxnId} {I J : Level}

/-- With one session, two different transactions are comparable in the session order. -/
theorem so_total (hs : SingleSession l) (ha : a ∈ ofTrace l) (hb : b ∈ ofTrace l) (hne : a ≠ b) :
    (ofTrace l).so a b ∨ (ofTrace l).so b a := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨x, hx, hxs, -⟩ := exists_arrival_of_mem_ofTrace ha
  obtain ⟨y, hy, hys, -⟩ := exists_arrival_of_mem_ofTrace hb
  have hsid : a.sid = b.sid := by rw [← hxs, ← hys, hs x hx, hs y hy]
  rcases Nat.lt_trichotomy a.idx b.idx with h | h | h
  · exact Or.inl ⟨hsid, h, hb⟩
  · obtain ⟨_, _⟩ := a
    obtain ⟨_, _⟩ := b
    exact absurd (by simp_all) hne
  · exact Or.inr ⟨hsid.symm, h, ha⟩

/-- With one session, the arrival order is the session order. -/
theorem ltOf_arrivalOrder_iff (hs : SingleSession l) :
    ltOf (arrivalOrder l) a b ↔ (ofTrace l).so a b := by
  refine ⟨fun h => ?_, ltOf_arrivalOrder_of_so⟩
  have hne : a ≠ b := fun e => ltOf_irrefl _ b (e ▸ h)
  rcases so_total hs (mem_arrivalOrder.mp h.mem_left) (mem_arrivalOrder.mp h.mem_right) hne
    with h' | h'
  · exact h'
  · exact absurd (ltOf_arrivalOrder_of_so h') (ltOf_asymm h)

variable [DecidableEq κ] [DecidableEq ν]

/-! ### The levels from RA to SER agree -/

/--
With one session, a history that satisfies RA has the arrival order as a commit order for SER.
Each earlier writer of a key is a session predecessor of the reader. Thus the RA axiom puts it
at or before the writer that the read returns.
-/
theorem satWith_ser_of_sat_ra (hs : SingleSession l) (h : ofTrace l ⊨ .ra) :
    SatWith .ser (ofTrace l).toAbs (ltOf (arrivalOrder l)) := by
  obtain ⟨co, hco⟩ := h
  have := hco.strictTotal
  have hS := toAbs_support (ofTrace l)
  have key : ∀ {a b}, a ∈ ofTrace l → b ∈ ofTrace l → co a b → ltOf (arrivalOrder l) a b := by
    intro a b ha hb hab
    have hne : a ≠ b := fun e => Std.Irrefl.irrefl (r := co) b (e ▸ hab)
    rcases so_total hs ha hb hne with h' | h'
    · exact ltOf_arrivalOrder_of_so h'
    · exact absurd (IsTrans.trans a b a hab (hco.rel_le _ _ (Or.inl h')))
        (Std.Irrefl.irrefl a)
  refine ⟨fun a b hab => ?_, fun t₃ j k t₁ t₂ hr hne hw hp => ?_⟩
  · exact key (mem_ids.mp (hS.rel_left hab)) (mem_ids.mp (hS.rel_right hab))
      (hco.rel_le _ _ hab)
  · exact key (mem_ids.mp (hS.writes hw)) (mem_ids.mp (hS.writer (List.mem_of_getElem? hr)))
      (hco.ax t₃ j k t₁ t₂ hr hne hw (Or.inl ((ltOf_arrivalOrder_iff hs).mp hp)))

/-- With one session, Read Atomic and Serializability are equivalent. -/
theorem sat_ra_iff_sat_ser (hs : SingleSession l) : ofTrace l ⊨ .ra ↔ ofTrace l ⊨ .ser :=
  ⟨fun h => sat_iff_exists_perm.mpr ⟨_, arrivalOrder_perm l, satWith_ser_of_sat_ra hs h⟩,
    fun h => ra_of_ser h⟩

/-- With one session, a level from RA to SER is equivalent to RA. -/
theorem sat_iff_sat_ra (hs : SingleSession l) (hI : .ra ≤ I) :
    ofTrace l ⊨ I ↔ ofTrace l ⊨ .ra :=
  ⟨fun h => h.mono hI, fun h => ((sat_ra_iff_sat_ser hs).mp h).mono (le_ser I)⟩

/--
**With one session, the levels from RA to SER are equivalent.** The input does not have to be
clean.
-/
theorem sat_iff_sat (hs : SingleSession l) (hI : .ra ≤ I) (hJ : .ra ≤ J) :
    ofTrace l ⊨ I ↔ ofTrace l ⊨ J :=
  (sat_iff_sat_ra hs hI).trans (sat_iff_sat_ra hs hJ).symm

/-! ### The serial execution in arrival order -/

/--
Let the history be differentiated and well-formed. With one session, the history satisfies a level
from RA to SER if and only if the serial execution in arrival order is possible.
-/
theorem sat_iff_execAll (hs : SingleSession l) (hd : (ofTrace l).Differentiated)
    (hwf : (ofTrace l).WellFormed) (hI : .ra ≤ I) :
    ofTrace l ⊨ I ↔ (execAll Store.empty (l.map Arrival.txn)).isSome := by
  rw [sat_iff_sat_ra hs hI, ← map_txn_arrivalOrder l]
  have h := serialOrder_iff hd (arrivalOrder_perm l)
  constructor
  · intro hsat
    exact (h.mpr ⟨hwf, satWith_ser_of_sat_ra hs hsat⟩).2
  · intro hex
    exact ra_of_ser (sat_iff_exists_perm.mpr ⟨_, arrivalOrder_perm l,
      (h.mp ⟨fun _ _ => ltOf_arrivalOrder_of_so, hex⟩).2⟩)

/-! ### Clean inputs and writer-first inputs -/

/-- The writer-first inputs with one session. The number of keys has no bound. -/
def OneSessionAnyKeys (l : List (Arrival κ ν)) : Prop := Admissible.writerFirst l ∧ SingleSession l

/--
**On clean inputs with one session, the levels from RA to SER are equivalent.** The general form
is `sat_iff_sat`.
-/
theorem sat_iff_sat_of_clean {l : List (Arrival ℕ ℕ)} (_hl : Targets.Clean l)
    (hs : SingleSession l) (hI : .ra ≤ I) (hJ : .ra ≤ J) : ofTrace l ⊨ I ↔ ofTrace l ⊨ J :=
  sat_iff_sat hs hI hJ

/--
**The serial execution decides RA on clean inputs with one session.** The history satisfies RA if
and only if the serial execution in arrival order is possible.
-/
theorem sat_ra_iff_execAll_of_clean {l : List (Arrival ℕ ℕ)} (hl : Targets.Clean l)
    (hs : SingleSession l) :
    ofTrace l ⊨ .ra ↔ (execAll Store.empty (l.map Arrival.txn)).isSome :=
  sat_iff_execAll hs (Targets.clean_iff.mp hl).1 (Targets.clean_iff.mp hl).2 le_rfl

end SingleSession

end IsolationMonitoring
