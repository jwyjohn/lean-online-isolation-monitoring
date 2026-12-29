module

public import IsolationMonitoring.Monitoring.Optimal.SI.ChainInv

/-!
# Necessary conditions for a step of the one-key checker

`wrK_concat` describes the reads after one more arrival without a late writer.
Each commit order for SER on the new history gives three conditions. The arrival reads at
most one version, the session can move to that version, and an update reads the last version of its
chain. The theorems `Inv.unique_read`, `Inv.unblocked` and `Inv.last` give these conditions.
The order also satisfies each constraint that `Core.join` adds to the order of the chains.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SI.OneKey

open History

variable {ν : Type} [DecidableEq ν] {l : List (Arrival Unit ν)} {a : Arrival Unit ν}
  {σ : Core ν} {lab : TxnId → Option (ν × ℕ)} {co : TxnId → TxnId → Prop}
  {w t u v : TxnId} {x y : ν × ℕ} {c r q : ν}

/-- A read with a writer is an old read or a read of the new transaction from an old writer.
An external read without a writer in the old history keeps this property. -/
theorem wrK_concat (ha : Admissible.noLateWriter (l ++ [a])) :
    (ofTrace (l ++ [a])).toAbs.wrK () w t ↔ (ofTrace l).toAbs.wrK () w t ∨
      t = (ofTrace l).nextId a.sid ∧
        ∃ c, ((), c) ∈ a.txn.extReads ∧ (ofTrace l).writer? () c = some w := by
  have le := ofTrace_le_of_prefix (List.prefix_append l [a])
  obtain ⟨_, hd, _, hr, hold⟩ := Admissible.noLateWriter_concat_iff.mp ha
  constructor
  · intro h
    have hm := mem_of_mem_reads h
    obtain ⟨c, he, hw⟩ := mem_toAbs_reads.mp h
    rw [ofTrace_concat] at hm
    rcases mem_push.mp hm with ht | rfl
    · rw [txn_of_le le ht] at he
      refine Or.inl (mem_toAbs_reads.mpr ⟨c, he, ?_⟩)
      obtain ⟨b, hb, _, hbt⟩ := exists_arrival_of_mem_ofTrace ht
      rw [hbt] at he
      cases hw' : (ofTrace l).writer? () c with
      | none =>
        have hn := hold b hb ((), c) he hw'
        rw [writer?_ofTrace_concat hd, ite_eq_right hn, hw'] at hw
        cases hw
      | some u => exact (writer?_of_le le hd hw').symm.trans hw
    · rw [txn_ofTrace_split] at he
      refine Or.inr ⟨rfl, c, he, ?_⟩
      have hs := (hr ((), c) he).resolve_right fun h => by
        change (ofTrace (l ++ [a])).writer? () c = none at h
        rw [h] at hw
        cases hw
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs
      exact hu.trans ((writer?_of_le le hd hu).symm.trans hw)
  · rintro (h | ⟨rfl, c, he, hw⟩)
    · exact ((toAbs_mono le hd).2.2 t).subset h
    · exact mem_toAbs_reads.mpr ⟨c, by rw [txn_ofTrace_split]; exact he, writer?_of_le le hd hw⟩

namespace Inv

variable (h : Inv (ofTrace l) σ lab) (ha : Admissible.noLateWriter (l ++ [a]))
  (hc : IsCommitOrder .ser (ofTrace (l ++ [a])).toAbs co)

include ha hc in
theorem restrict : IsCommitOrder .ser (ofTrace l).toAbs co :=
  hc.of_le (toAbs_mono (ofTrace_le_of_prefix (List.prefix_append l [a])) ha.1)

include h ha in
/-- A last write gives a new version. -/
theorem fresh (hw : a.txn.lastWrite () = some c) : σ.ver c = none := by
  rw [← Option.not_isSome_iff_eq_none, h.ver, writer?_ofTrace_isSome_iff]
  rintro ⟨b, hb, hbv⟩
  exact (differentiated_ofTrace_concat_iff.mp ha.1).2 b hb () c hbv hw

include h ha in
theorem read_slot (hx : x ∈ σ.readEntries a) :
    ∃ w, Slot (ofTrace l) σ x w ∧
      (ofTrace (l ++ [a])).toAbs.wrK () w ((ofTrace l).nextId a.sid) := by
  obtain ⟨c, he, hv⟩ := Core.mem_readEntries.mp hx
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((h.ver c).mp (by simp [hv]))
  exact ⟨w, ⟨c, hv, hw⟩, (wrK_concat ha).mpr (Or.inr ⟨rfl, c, he, hw⟩)⟩

include hc in
private theorem read_le
    (hr : (ofTrace (l ++ [a])).toAbs.wrK () w ((ofTrace l).nextId a.sid))
    (ht : (ofTrace (l ++ [a])).toAbs.Writes t ())
    (hlt : co t ((ofTrace l).nextId a.sid)) : t = w ∨ co t w := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
  by_cases e : t = w
  · exact Or.inl e
  · exact Or.inr (hc.ax _ j () w t hj e ht hlt)

include h ha hc in
/-- An arrival reads at most one version. -/
theorem unique_read (hx : x ∈ σ.readEntries a) (hy : y ∈ σ.readEntries a) : x = y := by
  have := hc.strictTotal
  obtain ⟨u, hu, hr⟩ := h.read_slot ha hx
  obtain ⟨v, hv, hs⟩ := h.read_slot ha hy
  have e : u = v := by
    by_contra hn
    have huv := (read_le hc hs (toAbs_writes_of_wrK hr)
      (hc.rel_le _ _ (Or.inr hr.wr))).resolve_left hn
    have hvu := (read_le hc hr (toAbs_writes_of_wrK hs)
      (hc.rel_le _ _ (Or.inr hs.wr))).resolve_left (Ne.symm hn)
    exact Std.Irrefl.irrefl u (IsTrans.trans _ _ _ huv hvu)
  subst v
  exact hu.eq_entry hv

include h ha hc in
theorem current_lt (hx : σ.cur a.sid = some x) :
    ∃ u, Slot (ofTrace l) σ x u ∧ co u ((ofTrace l).nextId a.sid) := by
  have := hc.strictTotal
  obtain ⟨u, t, hu, ht, hs, hr⟩ := h.current hx
  have he : (ofTrace (l ++ [a])).so t ((ofTrace l).nextId a.sid) := by
    rw [ofTrace_concat]
    exact so_push_nextId.mpr ⟨ht, hs⟩
  have ht' := hc.rel_le _ _ (Or.inl he)
  refine ⟨u, hu, ?_⟩
  rcases hr with rfl | hr
  · exact ht'
  · exact IsTrans.trans _ _ _ ((restrict ha hc).rel_le _ _ (Or.inr hr.wr)) ht'

include h ha hc in
theorem current_le (hx : σ.cur a.sid = some x) (hy : y ∈ σ.readEntries a) :
    ∃ u v, Slot (ofTrace l) σ x u ∧ Slot (ofTrace l) σ y v ∧ (u = v ∨ co u v) := by
  obtain ⟨u, hu, ht⟩ := h.current_lt ha hc hx
  obtain ⟨v, hv, hr⟩ := h.read_slot ha hy
  have le := toAbs_mono (ofTrace_le_of_prefix (List.prefix_append l [a])) ha.1
  exact ⟨u, v, hu, hv, read_le hc hr (hu.writes.mono le) ht⟩

include h ha hc in
/-- The session can move to the entry that the arrival reads. -/
theorem unblocked (hy : y ∈ σ.readEntries a) : σ.blocked a.sid y = false := by
  have := hc.strictTotal
  rw [← Bool.not_eq_true, Core.blocked_eq_true_iff]
  rintro ⟨x, hx, hlt⟩
  obtain ⟨u, v, hu, hv, huv⟩ := h.current_le ha hc hx hy
  have hvu := h.lt_co (restrict ha hc) hv hu hlt
  rcases huv with rfl | huv
  · exact Std.Irrefl.irrefl _ hvu
  · exact Std.Irrefl.irrefl _ (IsTrans.trans _ _ _ huv hvu)

include h ha hc in
/-- An update can only read the last version of its chain. -/
theorem last (hy : y ∈ σ.readEntries a) (hw : a.txn.lastWrite () = some c) :
    ¬ y.2 + 1 < σ.len y.1 := by
  intro hi
  obtain ⟨b, hb⟩ := h.wf.len_ver hi
  obtain ⟨w, hs⟩ := h.slot hb
  obtain ⟨p, hp, hr⟩ := h.parent hs
  obtain ⟨u, hu, hr'⟩ := h.read_slot ha hy
  obtain rfl : p = u := hp.eq_writer hu h.wf
  have le := toAbs_mono (ofTrace_le_of_prefix (List.prefix_append l [a])) ha.1
  have hw' : (ofTrace (l ++ [a])).toAbs.Writes ((ofTrace l).nextId a.sid) () := by
    rw [toAbs_writes_iff, txn_ofTrace_split]
    exact Txn.writes_of_lastWrite hw
  exact ne_nextId_of_mem hs.mem ((hc.mono (by decide : Level.si ≤ .ser)).noFork_of_si
    () p _ _ (AbsHistory.Child.mono le ⟨hr, hs.writes⟩) ⟨hr', hw'⟩)

include h ha hc in
theorem old_before (hb : σ.before r q = true) : Earlier (ofTrace (l ++ [a])) co r q := by
  obtain ⟨u, v, hu, hv, huv⟩ := h.before (restrict ha hc) hb
  have le := ofTrace_le_of_prefix (List.prefix_append l [a])
  exact ⟨u, v, writer?_of_le le ha.1 hu, writer?_of_le le ha.1 hv, huv⟩

include h ha hc in
/-- The relation after a move or a new first version agrees with the commit order for SER. -/
theorem join_before (ht : a.txn.lastWrite () = some c ∨ ∃ i, (c, i) ∈ σ.readEntries a)
    (hb : σ.join a.sid c r q = true) : Earlier (ofTrace (l ++ [a])) co r q := by
  have := hc.strictTotal
  rcases Core.join_iff.mp hb with hb | ⟨x, hx, hne, h₁, h₂⟩
  · exact h.old_before ha hc hb
  have le := ofTrace_le_of_prefix (List.prefix_append l [a])
  have mid : Earlier (ofTrace (l ++ [a])) co x.1 c := by
    rcases ht with hw | ⟨i, hy⟩
    · obtain ⟨u, hu, hun⟩ := h.current_lt ha hc hx
      obtain ⟨w, hw', he⟩ := h.first (restrict ha hc) (r := x.1) (i := x.2) hu
      refine ⟨w, _, writer?_of_le le ha.1 hw', writer?_ofTrace_split ha.1 hw, ?_⟩
      rcases he with rfl | hwu
      · exact hun
      · exact IsTrans.trans _ _ _ hwu hun
    · obtain ⟨u, v, hu, hv, he⟩ := h.current_le ha hc hx hy
      have huv := he.resolve_left fun e => hne (congrArg Prod.fst (hu.eq_entry (e ▸ hv)))
      obtain ⟨w, t, hw, ht, hwt⟩ := h.roots (restrict ha hc) hu hv hne huv
      exact ⟨w, t, writer?_of_le le ha.1 hw, writer?_of_le le ha.1 ht, hwt⟩
  have left : Earlier (ofTrace (l ++ [a])) co r c := by
    rcases h₁ with rfl | h₁
    · exact mid
    · exact (h.old_before ha hc h₁).trans mid
  rcases h₂ with rfl | h₂
  · exact left
  · exact left.trans (h.old_before ha hc h₂)

end Inv

end IsolationMonitoring.Optimal.SI.OneKey
