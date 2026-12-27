module

public import IsolationMonitoring.Monitoring.Staleness.Arrival
public import IsolationMonitoring.Isolation.Hierarchy

/-!
# Arrival staleness one

If each external read returns the latest version of its key that arrived, the arrival order is a
serial order. Thus the history satisfies each isolation level, and the checker that always accepts
is correct.

## Main definitions

* `Staleness.arrivalIds l`: the identifiers of the transactions in arrival order.

## Main statements

* `Staleness.arrivalIds_perm`: `arrivalIds l` contains each transaction of the history one time.
* `Staleness.satWith_ser_arrivalIds`: with arrival staleness 1, the arrival order is a commit order
  for Serializability.
* `Staleness.sat_of_fresh_one`: with arrival staleness 1, the history satisfies each level.
* `Staleness.trivial_monitors_stale_one`: the checker that always accepts gives the exact verdict on
  inputs with arrival staleness 1.
-/

@[expose] public section

namespace IsolationMonitoring

/-- The position order of a list with a new last element. -/
theorem ltOf_concat {α : Type*} [DecidableEq α] {p : List α} {a b t : α} (ht : t ∉ p) :
    ltOf (p ++ [t]) a b ↔ ltOf p a b ∨ a ∈ p ∧ b = t := by
  by_cases hb : b = t
  · subst hb
    rw [ltOf_append_cons_left ht]
    exact ⟨fun h => Or.inr ⟨h, rfl⟩, fun h => h.elim ltOf.mem_left And.left⟩
  · constructor
    · rintro ⟨h₁, h₂, h₃⟩
      have hbp : b ∈ p := (List.mem_append.mp h₂).resolve_right (by simp [hb])
      have hap : a ∈ p := by
        by_contra ha
        have hat : a = t := by simpa [ha] using h₁
        rw [hat, idxOf_append_cons_self ht, List.idxOf_append_of_mem hbp] at h₃
        exact absurd (List.idxOf_lt_length_of_mem hbp) (by omega)
      rw [List.idxOf_append_of_mem hap, List.idxOf_append_of_mem hbp] at h₃
      exact Or.inl ⟨hap, hbp, h₃⟩
    · rintro (⟨h₁, h₂, h₃⟩ | ⟨-, h⟩)
      · refine ⟨List.mem_append_left _ h₁, List.mem_append_left _ h₂, ?_⟩
        rw [List.idxOf_append_of_mem h₁, List.idxOf_append_of_mem h₂]
        exact h₃
      · exact absurd h hb

namespace Staleness

open History

variable {κ ν : Type}

/-- The identifiers of the arrivals `l` after the history `H`, in arrival order. -/
def arrivalIdsAux (H : History κ ν) : List (Arrival κ ν) → List TxnId
  | [] => []
  | a :: l => H.nextId a.sid :: arrivalIdsAux (H.add a) l

/-- The identifiers of the transactions in arrival order. -/
def arrivalIds (l : List (Arrival κ ν)) : List TxnId := arrivalIdsAux ∅ l

theorem arrivalIds_concat (l : List (Arrival κ ν)) (a : Arrival κ ν) :
    arrivalIds (l ++ [a]) = arrivalIds l ++ [(ofTrace l).nextId a.sid] := by
  have h : ∀ (l : List (Arrival κ ν)) (H : History κ ν),
      arrivalIdsAux H (l ++ [a]) = arrivalIdsAux H l ++ [(l.foldl add H).nextId a.sid] := by
    intro l
    induction l with
    | nil => exact fun H => rfl
    | cons b l ih => exact fun H => congrArg (H.nextId b.sid :: ·) (ih (H.add b))
  exact h l ∅

theorem mem_arrivalIds {l : List (Arrival κ ν)} {u : TxnId} :
    u ∈ arrivalIds l ↔ u ∈ ofTrace l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h (notMem_empty u)⟩
  | append_singleton l a ih =>
    rw [arrivalIds_concat, ofTrace_concat, add, mem_push, List.mem_append, ih, List.mem_singleton]

theorem nodup_arrivalIds (l : List (Arrival κ ν)) : (arrivalIds l).Nodup := by
  induction l using List.reverseRecOn with
  | nil => exact List.nodup_nil
  | append_singleton l a ih =>
    rw [arrivalIds_concat, List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, fun u hu v hv huv => ?_⟩
    rw [List.mem_singleton] at hv
    exact nextId_notMem _ _ (mem_arrivalIds.mp (hv ▸ huv ▸ hu))

/-- The arrival order contains each transaction of the history one time. -/
theorem arrivalIds_perm (l : List (Arrival κ ν)) : (arrivalIds l).Perm (ofTrace l).ids :=
  (List.perm_ext_iff_of_nodup (nodup_arrivalIds l) (nodup_ids _)).mpr fun _ =>
    mem_arrivalIds.trans mem_ids.symm

variable [DecidableEq κ] [DecidableEq ν] {l : List (Arrival κ ν)}

omit [DecidableEq ν] in
/-- The writer of the latest version of a key is after each other writer of the key. -/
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

/--
**The arrival order is a serial order.** If each external read returns the latest version of its key
that arrived, the arrival order is a commit order for Serializability.
-/
theorem satWith_ser_arrivalIds (hd : (ofTrace l).Differentiated) (hf : Fresh 1 l) :
    SatWith .ser (ofTrace l).toAbs (ltOf (arrivalIds l)) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun a b h => absurd (rel_mem_left h) (notMem_empty a), fun t₃ j k t₁ t₂ hr => ?_⟩
    exact absurd (mem_of_mem_reads (List.mem_of_getElem? hr)) (notMem_empty t₃)
  | append_singleton l a ih =>
    obtain ⟨hf', hreads⟩ := fresh_concat.mp hf
    rw [ofTrace_concat] at hd ⊢
    have hd' : (ofTrace l).Differentiated := hd.of_le (le_add _ a)
    obtain ⟨hrel, hax⟩ := ih hd' hf'
    have hnot : (ofTrace l).nextId a.sid ∉ arrivalIds l := fun h =>
      nextId_notMem _ _ (mem_arrivalIds.mp h)
    have h : GoodArrival (ofTrace l) a.sid a.txn := ⟨hd, hf'.readsResolved, fun kv hkv =>
      writer?_isSome_iff.mpr
        (exists_writer_of_mem_versions (List.mem_of_mem_take (hreads kv hkv)))⟩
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
      rw [writes_push_of_ne (ne_nextId ht₂)] at hw
      by_cases ht₃ : t₃ = (ofTrace l).nextId a.sid
      · subst ht₃
        rw [reads_push_new h] at hr
        obtain ⟨kv, hkv, hres⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hr)
        obtain ⟨w, hw₁, heq⟩ := Option.map_eq_some_iff.mp hres
        cases heq
        -- the value is the latest version of the key
        have hhead : (versions l kv.1).head? = some kv.2 := by
          have hmem := hreads kv hkv
          cases hv : versions l kv.1 with
          | nil => simp [hv] at hmem
          | cons v vs => simpa [hv, eq_comm] using hmem
        obtain ⟨u, hu, huv, hmax⟩ := exists_latest_writer hhead
        obtain rfl : u = t₁ := by
          have := (writer?_eq_some_iff hd').mpr ⟨hu, huv⟩
          rw [hw₁] at this
          exact (Option.some.inj this).symm
        exact (hmax t₂ ht₂ hw).resolve_left hne
      · rw [reads_push_of_ne h ht₃] at hr
        exact hax t₃ j k t₁ t₂ hr hne hw
          (((ltOf_concat hnot).mp hp).resolve_right fun h => ht₃ h.2)

/-- If each external read returns the latest version that arrived, the history satisfies each
level. -/
theorem sat_of_fresh_one (I : Level) (hd : (ofTrace l).Differentiated) (hf : Fresh 1 l) :
    ofTrace l ⊨ I := by
  have hser : ofTrace l ⊨ .ser :=
    sat_iff_exists_perm.mpr ⟨arrivalIds l, arrivalIds_perm l, satWith_ser_arrivalIds hd hf⟩
  exact hser.mono (by cases I <;> decide)

/-- The checker that always accepts is correct on inputs with arrival staleness 1. -/
theorem trivial_monitors_stale_one (I : Level) :
    (⟨Unit, (), fun _ _ => (), fun _ => true⟩ : OnlineChecker κ ν).Monitors I
      (Admissible.stale 1) :=
  fun _ hl => ⟨fun _ => sat_of_fresh_one I hl.differentiated hl.2, fun _ => rfl⟩

end Staleness

end IsolationMonitoring
