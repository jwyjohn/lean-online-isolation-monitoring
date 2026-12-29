module

public import IsolationMonitoring.Monitoring.Optimal.SER.Probes

/-!
# Update probes for Serializability

The probe reads two candidate values and writes a value that satisfies `Unused` in the
admissibility proof. On `resolvedUpdate`, the two inputs can resolve different reads.
`Agree.known` uses this probe to compare the sets of versions. `Agree.group` uses an update
of a current version to compare the paths to its writer and readers.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER

open History Admissible

/-- Read the candidate values `v` and `w` of key `k`, then write `z`.
The probe lemmas state when `z` must satisfy `Unused`. -/
def update (s k v w z : ℕ) : Arrival ℕ ℕ :=
  ⟨s, ⟨[.read k v, .read k w, .write k z]⟩⟩

/-- The value `z` differs from both candidates.
No external read or last write in `l` uses `(k, z)`. -/
def Unused (l : List (Arrival ℕ ℕ)) (k v w z : ℕ) : Prop :=
  z ≠ v ∧ z ≠ w ∧ ∀ b ∈ l, (k, z) ∉ b.txn.extReads ∧ b.txn.lastWrite k ≠ some z

variable {l r : List (Arrival ℕ ℕ)} {c d : Core} {s k v w z : ℕ} {t : Version}

theorem unused_both (l r : List (Arrival ℕ ℕ)) (k v w : ℕ) :
    ∃ z, Unused l k v w z ∧ Unused r k v w z := by
  obtain ⟨z, hz, h⟩ := exists_unused_value (read 0 (k, w) :: (l ++ r)) v
  have hw : z ≠ w := by
    rintro rfl
    exact (h _ List.mem_cons_self k).1 List.mem_cons_self
  exact ⟨z, ⟨hz, hw, fun b hb => h b (List.mem_cons_of_mem _ (List.mem_append_left _ hb)) k⟩,
    ⟨hz, hw, fun b hb => h b (List.mem_cons_of_mem _ (List.mem_append_right _ hb)) k⟩⟩

theorem reads_update (s k v w z : ℕ) :
    (update s k v w z).txn.extReads = [(k, v), (k, w)] := rfl

theorem writes_update (s k v w z : ℕ) :
    (update s k v w z).txn.writeKeys = [k] := rfl

theorem child_update (c : Core) (s k v w z : ℕ) :
    c.child (update s k v w z) (k, v) = c.known (k, v) := by
  simp [Core.child, Txn.Writes, reads_update, writes_update]

namespace Accepted

theorem adm_update (h : Accepted l c) (s : ℕ) (hz : Unused l k v w z)
    (hc : c.known (k, v) = true ∨ c.known (k, w) = true ∨ ∀ b ∈ l, ¬ b.txn.Writes k) :
    resolvedUpdate (l ++ [update s k v w z]) := by
  refine resolvedUpdate_concat_iff.mpr ⟨h.adm, h.adm.1.concat rfl ?_, ?_⟩
  · intro i u hu
    have hi : i = k := List.mem_singleton.mp (Txn.writes_of_lastWrite hu)
    subst i
    have he : z = u := by simpa [update, Txn.lastWrite, Txn.bufAux] using hu
    subst u
    exact ⟨by simp [reads_update, hz.1, hz.2.1], hz.2.2⟩
  · intro i hi
    obtain rfl : i = k := List.mem_singleton.mp hi
    rcases hc with hv | hw | hn
    · exact .inl ⟨v, List.mem_cons_self, (h.model.known _).mp hv⟩
    · exact .inl ⟨w, List.mem_cons_of_mem _ List.mem_cons_self, (h.model.known _).mp hw⟩
    exact .inr hn

/-- The checker accepts an admissible update probe when neither candidate has a child. -/
theorem accept_update (h : Accepted l c) (s : ℕ) (hz : Unused l k v w z)
    (hc : c.known (k, v) = true ∨ c.known (k, w) = true ∨ ∀ b ∈ l, ¬ b.txn.Writes k)
    (hv : c.closed (k, v) = false) (hw : c.closed (k, w) = false) :
    Accepted (l ++ [update s k v w z]) (c.add (update s k v w z)) := by
  refine ⟨h.adm_update s hz hc, ?_⟩
  rw [run_concat_of_some h.run]
  simp [Core.step, Core.fork, Core.cycle, Core.intoNew, reads_update, hv, hw,
    h.row_empty hv, h.row_empty hw]
  rfl

theorem group_current (h : Accepted l c) (hr : c.reach t (.rg (k, v)) = true) :
    c.known (k, v) = true ∧ c.closed (k, v) = false := by
  obtain ⟨_, u, _, hu, -⟩ := (h.model.reach _ _).mp hr
  refine ⟨(h.model.known _).mpr ?_, Bool.eq_false_iff.mpr fun hx =>
    hu.1 ((h.model.closed _).mp hx)⟩
  exact hu.2.elim (fun hw => Option.isSome_iff_exists.mpr ⟨u, hw⟩) fun hr => hr.1

theorem writer_group (h : Accepted l c) (hv : c.closed (k, v) = false)
    (hr : c.reach t (.ver (k, v)) = true) : c.reach t (.rg (k, v)) = true := by
  obtain ⟨a, b, ht, hb, hp⟩ := (h.model.reach _ _).mp hr
  refine (h.model.reach _ _).mpr ⟨a, b, ht, ⟨fun he => ?_, .inl hb⟩, hp⟩
  exact Bool.noConfusion (hv.symm.trans ((h.model.closed _).mpr he))

/-- Let the version have no child. After its update in an unused session, each other row
has the old group entry of this version in the new session column. -/
theorem update_session (h : Accepted l c) (hs : ∀ b ∈ l, b.sid ≠ s)
    (hv : c.closed (k, v) = false) (ht : t ≠ (k, v)) (z : ℕ) :
    (c.add (update s k v v z)).reach t (.sess s) = c.reach t (.rg (k, v)) := by
  have ha : (update s k v v z).sid = s := rfl
  simp only [Core.reach_add, Core.keep, Core.child, Core.joins, Core.intoNew, ha, Txn.Writes,
    reads_update, writes_update, h.unused_session hs]
  simp [ht]
  exact h.writer_group hv

end Accepted

namespace Agree

/-- Let two accepted states have equal writer columns. If only the first state knows
a version, no version of that key has a child in the first state. -/
theorem open_key (hl : Accepted l c) (hr : Accepted r d)
    (he : ∀ t x, c.reach t (.ver x) = d.reach t (.ver x)) (hv : c.known (k, v) = true)
    (hn : d.known (k, v) = false) (w : ℕ) : c.closed (k, w) = false := by
  have ho : c.closed (k, v) = false := by
    refine Bool.eq_false_iff.mpr fun hc => ?_
    obtain ⟨x, hx⟩ := hl.closed_iff.mp hc
    rw [he] at hx
    exact Bool.noConfusion (hn.symm.trans (hr.model.closed_known (hr.reach_closed hx)))
  by_cases hw : v = w
  · exact hw ▸ ho
  refine Bool.eq_false_iff.mpr fun hc => ?_
  rcases hl.comparable hv (hl.model.closed_known hc) hw with hx | hx
  · exact Bool.noConfusion (ho.symm.trans (hl.reach_closed hx))
  rw [he] at hx
  exact Bool.noConfusion (hn.symm.trans (hr.writer_known hx))

theorem known_imp (h : Agree l r c d) (hv : c.known (k, v) = true) : d.known (k, v) = true := by
  by_contra hn
  have ho := open_key h.left h.right h.writer hv (Bool.eq_false_iff.mpr hn)
  obtain ⟨w, hw⟩ : ∃ w, d.known (k, w) = true ∨ ∀ b ∈ r, ¬ b.txn.Writes k := by
    by_cases he : ∃ b ∈ r, b.txn.Writes k
    · obtain ⟨b, hb, hh⟩ := he
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hh)
      exact ⟨w, .inl (h.right.known_iff.mpr ⟨b, hb, hw⟩)⟩
    exact ⟨v, .inr fun b hb hbk => he ⟨b, hb, hbk⟩⟩
  obtain ⟨z, hl, hr⟩ := unused_both l r k v w
  have ho' (u : ℕ) : d.closed (k, u) = false := (h.closed _).symm.trans (ho u)
  have h' := h.concat (h.left.accept_update 0 hl (.inl hv) (ho v) (ho w))
    (h.right.accept_update 0 hr (.inr hw) (ho' v) (ho' w))
  have hc := h'.closed (k, v)
  simp only [Core.closed_add, child_update, ho v, ho' v, Bool.false_or] at hc
  exact hn (hc.symm.trans hv)

/-- Agreement on common continuations gives equal version membership. -/
theorem known (h : Agree l r c d) (x : Version) : c.known x = d.known x :=
  Bool.eq_iff_iff.mpr ⟨h.known_imp, h.symm.known_imp⟩

theorem group_imp (h : Agree l r c d) (hr : c.reach t (.rg (k, v)) = true) :
    d.reach t (.rg (k, v)) = true := by
  obtain ⟨hk, hv⟩ := h.left.group_current hr
  have ht : t ≠ (k, v) := by
    rintro rfl
    exact Bool.noConfusion (hv.symm.trans (h.left.reach_closed hr))
  have hk' := (h.known _).symm.trans hk
  have hv' := (h.closed _).symm.trans hv
  obtain ⟨z, hl, hu⟩ := unused_both l r k v v
  obtain ⟨s, hs⟩ := exists_unused_session (l ++ r)
  have h' := h.concat (h.left.accept_update s hl (.inl hk) hv hv)
    (h.right.accept_update s hu (.inl hk') hv' hv')
  have he := h'.session t s
  rw [h.left.update_session (fun b hb => hs b (List.mem_append_left _ hb)) hv ht,
    h.right.update_session (fun b hb => hs b (List.mem_append_right _ hb)) hv' ht] at he
  exact he.symm.trans hr

/-- Agreement on common continuations gives equal group entries. -/
theorem group (h : Agree l r c d) (t x : Version) : c.reach t (.rg x) = d.reach t (.rg x) :=
  Bool.eq_iff_iff.mpr ⟨h.group_imp, h.symm.group_imp⟩

end Agree

end IsolationMonitoring.Optimal.SER
