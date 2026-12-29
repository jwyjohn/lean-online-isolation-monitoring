module

public import IsolationMonitoring.Monitoring.ArrivalOrder
public import IsolationMonitoring.Monitoring.Optimal.SER.Updates
public import IsolationMonitoring.Monitoring.Optimal.SI.ManyProbes
public import Mathlib.Data.Finset.Max

/-!
# Update probes for Snapshot Isolation with many keys

The probe reads two candidate values of a key and writes a new value. The inputs
can resolve different reads. `Accepted.candidate` selects a value that has no child.
`Agree.known` tests which versions have a writer.

`Agree.group` tests a group column. An update in a new session makes the writer and
the direct predecessors of earlier readers sources of edges into that session.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SI.Many

open History Admissible Incremental
open SER (update Unused unused_both)

variable {l r : List (Arrival ℕ ℕ)} {c d : Core} {s k v w z : ℕ} {t x : Version}

namespace Core

theorem closed_of_rows {qs : Finset Port} (ht : t ∈ c.rows qs) : t ∈ c.closed := by
  obtain ⟨_, _, hp⟩ := (mem_rows _).mp ht
  exact mem_closed hp

/-- If none of the versions read has a child, the arrival creates no fork or cycle. -/
theorem step_of_current (a : Arrival ℕ ℕ) (h : ∀ t ∈ (c.event a).reads, t ∉ c.closed) :
    c.step a = some (c.add (c.event a)) := by
  simp only [step, Bool.or_eq_true, fork, cycle, decide_eq_true_eq]
  apply ite_eq_right
  rintro (⟨t, ht, hc⟩ | ⟨t, ht, hp⟩)
  · exact h t (Finset.mem_filter.mp ht).1 hc
  exact h t ht (closed_of_rows hp)

theorem reads_update (c : Core) (s k v w z : ℕ) :
    t ∈ (c.event (update s k v w z)).reads ↔ (t = (k, v) ∨ t = (k, w)) ∧ t ∈ c.known := by
  rw [event, Finset.mem_inter, List.mem_toFinset, SER.reads_update, List.mem_cons,
    List.mem_singleton]

theorem updates_update (c : Core) (s k v w z : ℕ) :
    t ∈ (c.event (update s k v w z)).updates ↔ t ∈ (c.event (update s k v w z)).reads := by
  refine Finset.mem_filter.trans (and_iff_left_of_imp fun ht => ?_)
  rcases ((reads_update _ _ _ _ _ _).mp ht).1 with rfl | rfl <;> exact List.mem_cons_self

/-- If the version has no child, the update adds a path to its session exactly
when it finds a writer for the version. -/
theorem update_known (hv : (k, v) ∉ c.closed) (s w z : ℕ) :
    ((k, v), .session s) ∈ (c.add (c.event (update s k v w z))).paths ↔ (k, v) ∈ c.known := by
  refine (session_add (c.event (update s k v w z))).trans ?_
  rw [or_iff_left (fun ht => hv (closed_of_rows ht)), updates_update, reads_update]
  exact and_iff_right (.inl rfl)

end Core

namespace Accepted

/-- For each key, some value has no child. The value has a writer or the key
has no writer in the input. -/
theorem candidate (h : Accepted l c) (k : ℕ) :
    ∃ w, (k, w) ∉ c.closed ∧ ((k, w) ∈ c.known ∨ ∀ b ∈ l, ¬ b.txn.Writes k) := by
  by_cases he : ∃ b ∈ l, b.txn.Writes k
  · let H := ofTrace (eraseUnresolved l)
    let writers := H.ids.toFinset.filter fun u => (H.txn u).Writes k
    have mem (u) : u ∈ writers ↔ u ∈ H ∧ (H.txn u).Writes k := by
      rw [Finset.mem_filter, List.mem_toFinset, mem_ids]
    have hn : writers.Nonempty := by
      obtain ⟨a, ha, hk⟩ := (exists_mem_ofTrace_iff (P := fun T => T.Writes k)).mpr he
      refine ⟨a, (mem a).mpr ⟨mem_ofTrace_eraseReads.mpr ha, ?_⟩⟩
      simpa only [H, eraseUnresolved, txn_ofTrace_eraseReads, Txn.Writes,
        Txn.writeKeys_eraseReads] using hk
    obtain ⟨u, hu, hm⟩ := writers.exists_max_image (arrivalPos (eraseUnresolved l)) hn
    obtain ⟨hu, hk⟩ := (mem u).mp hu
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hk)
    have hf := h.adm.1.writerFirst_eraseUnresolved
    have hw' := (writer?_eq_some_iff hf.1).mpr ⟨hu, hw⟩
    refine ⟨w, ?_, .inl ((h.model.known _).mpr (Option.isSome_iff_exists.mpr ⟨u, hw'⟩))⟩
    intro hc
    obtain ⟨a, ha⟩ := h.model.closed.mp hc
    exact Nat.not_lt.mpr (hm a ((mem a).mpr ⟨ha.mem, ha.2⟩)) (rel_forward hf (ha.abs hw').rel)
  refine ⟨0, ?_, .inr fun b hb hk => he ⟨b, hb, hk⟩⟩
  intro hc
  have hw := (known_run h.run (k, 0)).mp (h.closed_known hc)
  obtain ⟨b, hb, hk⟩ := writer?_ofTrace_isSome_iff.mp hw
  exact he ⟨b, hb, Txn.writes_of_lastWrite hk⟩

theorem adm_update (h : Accepted l c) (s : ℕ) (hz : Unused l k v w z)
    (hc : (k, v) ∈ c.known ∨ (k, w) ∈ c.known ∨ ∀ b ∈ l, ¬ b.txn.Writes k) :
    resolvedUpdate (l ++ [update s k v w z]) := by
  refine resolvedUpdate_concat_iff.mpr ⟨h.adm, h.adm.1.concat rfl ?_, ?_⟩
  · intro i u hu
    obtain rfl : i = k := List.mem_singleton.mp (Txn.writes_of_lastWrite hu)
    obtain rfl : z = u := by simpa [update, Txn.lastWrite, Txn.bufAux] using hu
    exact ⟨by simp [SER.reads_update, hz.1, hz.2.1], hz.2.2⟩
  · intro i hi
    obtain rfl : i = k := List.mem_singleton.mp hi
    rcases hc with hv | hw | hn
    · exact .inl ⟨v, List.mem_cons_self, (known_run h.run _).mp hv⟩
    · exact .inl ⟨w, List.mem_cons_of_mem _ List.mem_cons_self, (known_run h.run _).mp hw⟩
    exact .inr hn

/-- Start with an accepted input in `resolvedUpdate`. Let the new value satisfy
`Unused` and let both candidate versions have no child. If the probe reads a
known version or writes the key for the first time, the extension satisfies `Accepted`. -/
theorem accept_update (h : Accepted l c) (s : ℕ) (hz : Unused l k v w z)
    (hc : (k, v) ∈ c.known ∨ (k, w) ∈ c.known ∨ ∀ b ∈ l, ¬ b.txn.Writes k)
    (hv : (k, v) ∉ c.closed) (hw : (k, w) ∉ c.closed) :
    Accepted (l ++ [update s k v w z]) (c.add (c.event (update s k v w z))) := by
  refine ⟨h.adm_update s hz hc, ?_⟩
  rw [h.run_concat]
  apply Core.step_of_current
  intro t ht
  rcases ((Core.reads_update _ _ _ _ _ _).mp ht).1 with rfl | rfl
  · exact hv
  exact hw

theorem group_current (h : Accepted l c) (hp : (t, .group x) ∈ c.paths) :
    x ∈ c.known ∧ x ∉ c.closed := by
  obtain ⟨_, u, _, hu, -⟩ := (h.model.paths _ _).mp hp
  refine ⟨(h.model.known _).mpr ?_, fun hc => hu.1 (h.model.closed.mp hc)⟩
  rcases hu.2 with hw | ⟨a, he, hr⟩
  · exact Option.isSome_iff_exists.mpr ⟨u, hw⟩
  exact h.adm.1.writerFirst_eraseUnresolved.readsResolved a
    (mem_ids.mpr (mem_of_rel he).2) x hr

theorem writer_group (h : Accepted l c) (hv : x ∉ c.closed)
    (hp : (t, .writer x) ∈ c.paths) : (t, .group x) ∈ c.paths := by
  obtain ⟨a, u, ha, hu, he⟩ := (h.model.paths _ _).mp hp
  exact (h.model.paths _ _).mpr
    ⟨a, u, ha, ⟨fun hc => hv (h.model.closed.mpr hc), .inl hu⟩, he⟩

/-- An update of a current version in an unused session copies the group column
to the session column. Only the new row has an extra entry. -/
theorem update_session (h : Accepted l c) (hs : ∀ b ∈ l, b.sid ≠ s)
    (hk : (k, v) ∈ c.known) (hv : (k, v) ∉ c.closed) (ht : t ≠ (k, v)) (z : ℕ) :
    (t, .session s) ∈ (c.add (c.event (update s k v v z))).paths ↔
      (t, .group (k, v)) ∈ c.paths := by
  have he : (c.event (update s k v v z)).sid = s := rfl
  have hr (a : Version) : a ∈ (c.event (update s k v v z)).reads ↔ a = (k, v) := by
    rw [Core.reads_update, or_self]
    exact and_iff_left_of_imp fun ha => ha.symm ▸ hk
  refine (Core.session_add (c.event (update s k v v z))).trans ?_
  simp only [Core.rows_incoming, Core.rows_parents, he, h.unused_session hs,
    Core.updates_update, hr, ht, false_or, exists_eq_left]
  exact ⟨fun hp => hp.elim (h.writer_group hv) id, Or.inr⟩

end Accepted

namespace Agree

theorem known_imp (h : Agree l r c d) (hk : (k, v) ∈ c.known) : (k, v) ∈ d.known := by
  by_contra hn
  have hv : (k, v) ∉ d.closed := fun hc => hn (h.right.closed_known hc)
  obtain ⟨w, hw, hc⟩ := h.right.candidate k
  obtain ⟨z, hl, hr⟩ := unused_both l r k v w
  have hv' : (k, v) ∉ c.closed := fun ht => hv ((h.closed _).mp ht)
  have hw' : (k, w) ∉ c.closed := fun ht => hw ((h.closed _).mp ht)
  have h' := h.concat (h.left.accept_update 0 hl (.inl hk) hv' hw')
    (h.right.accept_update 0 hr (.inr hc) hv hw)
  have he := h'.session (k, v) 0
  rw [Core.update_known hv', Core.update_known hv] at he
  exact hn (he.mp hk)

/-- An update can read two candidate values in `resolvedUpdate`. A read in the same
session then tests whether a candidate has a writer. -/
theorem known (h : Agree l r c d) (x : Version) : x ∈ c.known ↔ x ∈ d.known :=
  ⟨h.known_imp, h.symm.known_imp⟩

theorem group_imp (h : Agree l r c d) (hp : (t, .group (k, v)) ∈ c.paths) :
    (t, .group (k, v)) ∈ d.paths := by
  obtain ⟨hk, hv⟩ := h.left.group_current hp
  have ht : t ≠ (k, v) := by
    rintro rfl
    exact hv (Core.mem_closed hp)
  have hk' := (h.known _).mp hk
  have hv' : (k, v) ∉ d.closed := fun hc => hv ((h.closed _).mpr hc)
  obtain ⟨z, hl, hr⟩ := unused_both l r k v v
  obtain ⟨s, hs⟩ := exists_unused_session (l ++ r)
  have h' := h.concat (h.left.accept_update s hl (.inl hk) hv hv)
    (h.right.accept_update s hr (.inl hk') hv' hv')
  have he := h'.session t s
  rw [h.left.update_session (fun b hb => hs b (List.mem_append_left _ hb)) hk hv ht,
    h.right.update_session (fun b hb => hs b (List.mem_append_right _ hb)) hk' hv' ht] at he
  exact he.mp hp

/-- An update and a read in a new session test the group of a version.
This includes the paths to direct predecessors of earlier readers. -/
theorem group (h : Agree l r c d) (t x : Version) :
    (t, .group x) ∈ c.paths ↔ (t, .group x) ∈ d.paths :=
  ⟨h.group_imp, h.symm.group_imp⟩

end Agree

end IsolationMonitoring.Optimal.SI.Many
