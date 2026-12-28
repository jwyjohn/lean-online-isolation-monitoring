module

public import IsolationMonitoring.Monitoring.ArrivalOrder
public import IsolationMonitoring.Monitoring.Trace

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

* `SingleSession l` in `Model/Stream.lean` requires one session index for all arrivals.
* `SingleSession.OneSessionAnyKeys l`: the input `l` is writer-first, and at most one session index
  occurs in its arrivals. The definition gives no bound on the keys.

The arrival order is the list `Incremental.arrivalIds l` of `Monitoring/ArrivalOrder.lean`.

## Main statements

* `ltOf_arrivalOrder_iff`: with one session, the arrival order is the session order.
* `satWith_ser_of_sat_ra`: with one session, RA implies `SatWith` for SER with the finite arrival
  order.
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

namespace SingleSession

open Incremental (arrivalIds mem_arrivalIds arrivalIds_perm map_txn_arrivalIds
  ltOf_arrivalIds_of_so)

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
    ltOf (arrivalIds l) a b ↔ (ofTrace l).so a b := by
  refine ⟨fun h => ?_, ltOf_arrivalIds_of_so⟩
  have hne : a ≠ b := fun e => ltOf_irrefl _ b (e ▸ h)
  rcases so_total hs (mem_arrivalIds.mp h.mem_left) (mem_arrivalIds.mp h.mem_right) hne
    with h' | h'
  · exact h'
  · exact absurd (ltOf_arrivalIds_of_so h') (ltOf_asymm h)

variable [DecidableEq κ] [DecidableEq ν]

/-! ### The levels from RA to SER agree -/

/--
With one session, RA implies `SatWith` for SER with the finite arrival order. Each earlier writer
of a key is a session predecessor of the reader. Thus the RA axiom puts it at or before the writer
that the read returns.
-/
theorem satWith_ser_of_sat_ra (hs : SingleSession l) (h : ofTrace l ⊨ .ra) :
    SatWith .ser (ofTrace l).toAbs (ltOf (arrivalIds l)) := by
  obtain ⟨co, hco⟩ := h
  have := hco.strictTotal
  have hS := toAbs_support (ofTrace l)
  have key : ∀ {a b}, a ∈ ofTrace l → b ∈ ofTrace l → co a b → ltOf (arrivalIds l) a b := by
    intro a b ha hb hab
    have hne : a ≠ b := fun e => Std.Irrefl.irrefl (r := co) b (e ▸ hab)
    rcases so_total hs ha hb hne with h' | h'
    · exact ltOf_arrivalIds_of_so h'
    · exact absurd (IsTrans.trans a b a hab (hco.rel_le _ _ (Or.inl h')))
        (Std.Irrefl.irrefl a)
  refine ⟨fun a b hab => ?_, fun t₃ j k t₁ t₂ hr hne hw hp => ?_⟩
  · exact key (mem_ids.mp (hS.rel_left hab)) (mem_ids.mp (hS.rel_right hab))
      (hco.rel_le _ _ hab)
  · exact key (mem_ids.mp (hS.writes hw)) (mem_ids.mp (hS.writer (List.mem_of_getElem? hr)))
      (hco.ax t₃ j k t₁ t₂ hr hne hw (Or.inl ((ltOf_arrivalOrder_iff hs).mp hp)))

/-- With one session, Read Atomic and Serializability are equivalent. -/
theorem sat_ra_iff_sat_ser (hs : SingleSession l) : ofTrace l ⊨ .ra ↔ ofTrace l ⊨ .ser :=
  ⟨fun h => sat_iff_exists_perm.mpr ⟨_, arrivalIds_perm l, satWith_ser_of_sat_ra hs h⟩,
    fun h => ra_of_ser h⟩

/-- With one session, a level from RA to SER is equivalent to RA. -/
theorem sat_iff_sat_ra (hs : SingleSession l) (hI : .ra ≤ I) :
    ofTrace l ⊨ I ↔ ofTrace l ⊨ .ra :=
  ⟨fun h => h.mono hI, fun h => ((sat_ra_iff_sat_ser hs).mp h).mono (Level.le_ser I)⟩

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
  rw [sat_iff_sat_ra hs hI, ← map_txn_arrivalIds l]
  have h := serialOrder_iff hd (arrivalIds_perm l)
  constructor
  · intro hsat
    exact (h.mpr ⟨hwf, satWith_ser_of_sat_ra hs hsat⟩).2
  · intro hex
    exact ra_of_ser (sat_iff_exists_perm.mpr ⟨_, arrivalIds_perm l,
      (h.mp ⟨fun _ _ => ltOf_arrivalIds_of_so, hex⟩).2⟩)

/-! ### Clean inputs and writer-first inputs -/

/-- The writer-first inputs with at most one session index in the arrivals. The definition gives no
bound on the keys. -/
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
