module

public import IsolationMonitoring.Monitoring.ArrivalOrder
public import IsolationMonitoring.Monitoring.GoodArrival
public import IsolationMonitoring.Monitoring.Staleness.Basic
public import IsolationMonitoring.Database.Serial
public import IsolationMonitoring.Isolation.Hierarchy

/-!
# Arrival staleness one

Let each external read return the latest version of its key that arrived before the reader. This
file gives two statements about the arrival order.

* The first statement is about the abstract history. If the input is differentiated, the finite
  arrival order satisfies `SatWith` for Serializability. Thus the history satisfies each isolation
  level.
* The second statement is about serial execution. A serial database can run the transactions in the
  arrival order. This statement also needs internal consistency, because the abstract history does
  not contain the internal reads. The inputs of `Admissible.stale 1` satisfy all the conditions.

## Main statements

* `Staleness.satWith_ser_arrivalIds`: the statement about the abstract history.
* `Staleness.sat_of_fresh_one`: a differentiated input with `Fresh 1` satisfies each level.
* `Staleness.serialOrder_arrivalIds`: the statement about serial execution. For each input of
  `Admissible.stale 1`, the arrival order is a serial schedule of the history.
* `Staleness.trivial_monitors_stale_one`: the checker that always accepts gives the exact verdict on
  the inputs of `Admissible.stale 1`.
-/

@[expose] public section

namespace IsolationMonitoring.Staleness

/-- A checker with one state that accepts every input. -/
def unitChecker (κ ν : Type) : OnlineChecker κ ν where
  State := Unit
  init := ()
  step _ _ := ()
  verdict _ := true

end IsolationMonitoring.Staleness

namespace IsolationMonitoring.SI.Front

/-- Alias of `IsolationMonitoring.Staleness.unitChecker`. -/
alias unitChecker := IsolationMonitoring.Staleness.unitChecker

end IsolationMonitoring.SI.Front

namespace IsolationMonitoring.Staleness

open History
open Incremental (arrivalIds mem_arrivalIds arrivalIds_concat arrivalIds_perm)

variable {κ ν : Type} [DecidableEq κ] {l : List (Arrival κ ν)}

/-- Let `v` be the value of the latest version of key `k`. Then a transaction exists whose last
write of `k` has the value `v`. Each other writer of `k` is before it in the arrival order. -/
theorem exists_latest_writer {k : κ} {v : ν} (h : (versions l k).head? = some v) :
    ∃ u ∈ ofTrace l, ((ofTrace l).txn u).lastWrite k = some v ∧
      ∀ c ∈ ofTrace l, k ∈ ((ofTrace l).txn c).writeKeys → c = u ∨ ltOf (arrivalIds l) c u := by
  induction l using List.reverseRecOn with
  | nil => exact absurd h (by simp)
  | append_singleton l a ih =>
    have hnot : (ofTrace l).nextId a.sid ∉ arrivalIds l := fun h =>
      nextId_notMem _ _ (mem_arrivalIds.mp h)
    rw [versions_concat] at h
    rw [arrivalIds_concat, ofTrace_concat, add]
    cases hw : a.txn.lastWrite k with
    | some v' =>
      rw [hw] at h
      obtain rfl : v' = v := by simpa using h
      refine ⟨_, mem_push.mpr (Or.inr rfl), by rw [txn_push_nextId]; exact hw, fun c hc _ => ?_⟩
      rcases mem_push.mp hc with hc | hc
      · exact Or.inr ((ltOf_concat hnot).mpr (Or.inr ⟨mem_arrivalIds.mpr hc, rfl⟩))
      · exact Or.inl hc
    | none =>
      rw [hw] at h
      obtain ⟨u, hu, hv, hmax⟩ := ih h
      refine ⟨u, mem_push.mpr (Or.inl hu), by rw [txn_push_of_mem _ _ hu]; exact hv,
        fun c hc hck => ?_⟩
      rcases mem_push.mp hc with hc | rfl
      · rw [txn_push_of_mem _ _ hc] at hck
        exact (hmax c hc hck).imp_right fun h => (ltOf_concat hnot).mpr (Or.inl h)
      · rw [txn_push_nextId] at hck
        exact absurd hck (Txn.lastWrite_eq_none.mp hw)

variable [DecidableEq ν]

/--
**The finite arrival order is a witness for SER.** Let an input be differentiated, and let each
external read return the latest version of its key that arrived before the reader. Then the abstract
history satisfies `SatWith` for Serializability with the arrival order.

This statement does not speak about internal reads. See `serialOrder_arrivalIds` for the statement
about serial execution.
-/
theorem satWith_ser_arrivalIds (hd : (ofTrace l).Differentiated) (hf : Fresh 1 l) :
    SatWith .ser (ofTrace l).toAbs (ltOf (arrivalIds l)) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun a b h => absurd (mem_of_rel h).1 (notMem_empty a), fun t₃ j k t₁ t₂ hr => ?_⟩
    exact absurd (mem_of_mem_reads (List.mem_of_getElem? hr)) (notMem_empty t₃)
  | append_singleton l a ih =>
    obtain ⟨hf', hreads⟩ := fresh_concat.mp hf
    rw [ofTrace_concat] at hd ⊢
    have hd' : (ofTrace l).Differentiated := hd.of_le (le_add _ a)
    obtain ⟨hrel, hax⟩ := ih hd' hf'
    have hnot : (ofTrace l).nextId a.sid ∉ arrivalIds l := fun h =>
      nextId_notMem _ _ (mem_arrivalIds.mp h)
    have h : GoodArrival (ofTrace l) a.sid a.txn := ⟨hd, hf'.readsResolved, fun _ hkv =>
      hf.writer?_isSome (List.prefix_refl _) hkv⟩
    rw [arrivalIds_concat, add]
    constructor
    · intro x y hxy
      refine (ltOf_concat hnot).mpr ?_
      rcases (rel_push h).mp hxy with hxy | ⟨hp, rfl⟩
      · exact Or.inl (hrel _ _ hxy)
      · exact Or.inr ⟨mem_arrivalIds.mpr hp.mem, rfl⟩
    · intro t₃ j k t₁ t₂ hr hne hw hp
      have hp : ltOf (arrivalIds l ++ [(ofTrace l).nextId a.sid]) t₂ t₃ := hp
      refine (ltOf_concat hnot).mpr (Or.inl ?_)
      have ht₂ : t₂ ∈ ofTrace l := mem_arrivalIds.mp
        (((ltOf_concat hnot).mp hp).elim ltOf.mem_left And.left)
      rw [writes_push_of_ne (ne_nextId_of_mem ht₂)] at hw
      by_cases ht₃ : t₃ = (ofTrace l).nextId a.sid
      · subst ht₃
        rw [reads_push_new h] at hr
        obtain ⟨kv, hkv, hres⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hr)
        obtain ⟨w, hw₁, heq⟩ := Option.map_eq_some_iff.mp hres
        cases heq
        -- the value is the latest version of the key
        have hhead := hreads kv hkv
        rw [List.take_one] at hhead
        obtain ⟨u, hu, huv, hmax⟩ := exists_latest_writer (Option.mem_toList.mp hhead)
        obtain rfl : u = t₁ := by
          have := (writer?_eq_some_iff hd').mpr ⟨hu, huv⟩
          rw [hw₁] at this
          exact (Option.some.inj this).symm
        exact (hmax t₂ ht₂ hw).resolve_left hne
      · rw [reads_push_of_ne h ht₃] at hr
        exact hax t₃ j k t₁ t₂ hr hne hw
          (((ltOf_concat hnot).mp hp).resolve_right fun h => ht₃ h.2)

/-- Let an input be differentiated, and let each external read return the latest version of its key
that arrived before the reader. Then the history satisfies each level. -/
theorem sat_of_fresh_one (I : Level) (hd : (ofTrace l).Differentiated) (hf : Fresh 1 l) :
    ofTrace l ⊨ I := by
  have hser : ofTrace l ⊨ .ser :=
    sat_iff_exists_perm.mpr ⟨arrivalIds l, arrivalIds_perm l, satWith_ser_arrivalIds hd hf⟩
  exact hser.mono (Level.le_ser I)

/--
**The arrival order is a serial order.** For each input with arrival staleness 1, the arrival order
is a serial schedule of the history. A serial database can run the transactions in this order, and
each read returns its value.
-/
theorem serialOrder_arrivalIds (h : Admissible.stale 1 l) :
    (ofTrace l).SerialOrder (arrivalIds l) :=
  ⟨arrivalIds_perm l, (serialOrder_iff h.differentiated (arrivalIds_perm l)).mpr
    ⟨h.1.wellFormed, satWith_ser_arrivalIds h.differentiated h.2⟩⟩

/-- For each level, the checker that always accepts is correct on the inputs with arrival
staleness 1. -/
theorem trivial_monitors_stale_one (I : Level) :
    (unitChecker κ ν).Monitors I (Admissible.stale 1) :=
  fun _ hl => ⟨fun _ => sat_of_fresh_one I hl.differentiated hl.2, fun _ => rfl⟩

end IsolationMonitoring.Staleness
