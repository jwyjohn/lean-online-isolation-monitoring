module

public import IsolationMonitoring.Monitoring.Staleness.Invariant

/-!
# One step of the checker for inputs with a staleness bound

## Main statements

* `Staleness.kept_update`: each transaction that the checker keeps after `update` is the new
  transaction, or the checker kept it before.
* `Staleness.Inv.update`: for RC, RA, and CC, one arrival keeps the invariant. The arrival must
  satisfy `GoodArrival`, and the writers of its external reads must be live.
-/

@[expose] public section

namespace IsolationMonitoring.Staleness

open History Relation

variable {κ ν : Type} [DecidableEq κ]

section Syntax

variable {I : Level} {d : ℕ} {σ : State κ ν} {s : ℕ} {T : Txn κ ν} {rs : List (κ × TxnId)}
  {u a b : TxnId} {e : Anchor κ}

theorem newId_mem_live : newId s (σ.prev s) ∈ (update I d σ s T rs).live :=
  List.mem_append_right _ List.mem_cons_self

/-- A live transaction after `update` is the new transaction, or it was live before. -/
theorem live_update (h : u ∈ (update I d σ s T rs).live) :
    u = newId s (σ.prev s) ∨ u ∈ σ.live := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    rcases List.mem_append.mp (mem_of_mem_trim he) with he | he
    · exact Or.inl (mem_newVersions.mp he).2
    · exact Or.inr (List.mem_append_left _ (List.mem_map_of_mem he))
  · rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (List.mem_append_right _ (List.mem_filter.mp h).1)

theorem mem_anchors_update : e ∈ (update I d σ s T rs).anchors ↔
    e ∈ newAnchors (candidates T σ.anchors (σ.prev s ++ rs.map Prod.snd) (newId s (σ.prev s))) ∨
      e ∈ σ.anchors ∧ e.node ∈ (update I d σ s T rs).live := by
  refine List.mem_append.trans (or_congr Iff.rfl ?_)
  rw [List.mem_filter, decide_eq_true_eq]
  exact Iff.rfl

/--
**Only the new transaction is added.** A kept transaction after `update` is the new transaction, or
the checker kept it before.
-/
theorem kept_update (h : u ∈ (update I d σ s T rs).kept) :
    u ∈ σ.kept ∨ u = newId s (σ.prev s) := by
  rcases List.mem_append.mp h with h | h
  · rcases live_update h with h | h
    · exact Or.inr h
    · exact Or.inl (List.mem_append_left _ h)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    rcases mem_anchors_update.mp he with he | ⟨he, -⟩
    · obtain ⟨-, ⟨h, -⟩ | ⟨p, -, h⟩⟩ := mem_candidates.mp (mem_newAnchors.mp he).1
      · exact Or.inr h
      · exact Or.inl (Inv.writer_mem_kept (e := ⟨p, e.key, e.writer⟩) h)
    · exact Or.inl (Inv.writer_mem_kept he)

theorem mem_reach_update : (a, b) ∈ (update I d σ s T rs).reach ↔
    a ∈ (update I d σ s T rs).kept ∧ b ∈ (update I d σ s T rs).kept ∧
      (a, b) ∈ (FinRel.addEdges (σ.reach, σ.violation)
        (newEdges I σ.anchors (σ.prev s) rs (newId s (σ.prev s)))).1 := by
  refine List.mem_filter.trans ?_
  rw [List.mem_product, List.mem_dedup, List.mem_dedup, decide_eq_true_eq, and_assoc]
  exact Iff.rfl

end Syntax

variable [DecidableEq ν] {H : History κ ν} {σ : State κ ν} {s : ℕ} {T : Txn κ ν} {I : Level}
  {d : ℕ} {e : Anchor κ}

/-- Let the arrival satisfy `GoodArrival`. Then the anchors of each transaction of `H` do not
change. -/
theorem isAnchor_push_of_ne (h : GoodArrival H s T) (he : e.node ∈ H) :
    IsAnchor (H.push s T) e ↔ IsAnchor H e := by
  have hr : ∀ a, ReflTransGen (H.push s T).toAbs.rel a e.node ↔
      ReflTransGen H.toAbs.rel a e.node := fun a =>
    reflTransGen_rel_push_of_ne h (ne_nextId_of_mem he)
  have hw : ∀ a, ReflTransGen H.toAbs.rel a e.node →
      ((H.push s T).toAbs.Writes a e.key ↔ H.toAbs.Writes a e.key) := fun a ha =>
    writes_push_of_ne (ne_nextId_of_mem (reflTransGen_rel_mem ha he))
  simp only [IsAnchor, hr]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨(hw _ h₂).mp h₁, h₂, fun a hs ha har => h₃ a hs ((hw a har).mpr ha) har⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨(hw _ h₂).mpr h₁, h₂, fun a hs ha har => h₃ a hs ((hw a har).mp ha) har⟩

namespace Inv

variable (inv : Inv I H σ)
include inv

/-- Let the invariant hold, let the arrival satisfy `GoodArrival`, and let the writers of its
external reads be live. Then the checker finds exactly the anchors of the new transaction. -/
theorem mem_newAnchors_iff (h : GoodArrival H s T)
    (hlive : ∀ w ∈ (newReads H T).map Prod.snd, w ∈ σ.live) :
    e ∈ newAnchors (candidates T σ.anchors (σ.prev s ++ (newReads H T).map Prod.snd)
      (H.nextId s)) ↔ e.node = H.nextId s ∧ IsAnchor (H.push s T) e := by
  obtain ⟨u, x, a⟩ := e
  -- each candidate is a writer that is the new transaction or one of its ancestors
  have hsound : ∀ c, (⟨H.nextId s, x, c⟩ : Anchor κ) ∈ candidates T σ.anchors
      (σ.prev s ++ (newReads H T).map Prod.snd) (H.nextId s) →
      (H.push s T).toAbs.Writes c x ∧ ReflTransGen (H.push s T).toAbs.rel c (H.nextId s) := by
    intro c hc
    obtain ⟨-, ⟨rfl, hx⟩ | ⟨p, hp, hA⟩⟩ := mem_candidates.mp hc
    · exact ⟨writes_push_new.mpr hx, ReflTransGen.refl⟩
    · obtain ⟨-, hw, hcp, -⟩ := (inv.anchors _).mp hA
      exact ⟨(writes_push_of_ne (ne_nextId_of_mem (mem_of_toAbs_writes hw))).mpr hw,
        ((transGen_rel_push h).mpr (Or.inr ⟨⟨p, inv.parent_of_mem hp, hcp⟩, rfl⟩)).to_reflTransGen⟩
  -- each such writer has a candidate at or after it in its session
  have hcompl : ∀ c, (H.push s T).toAbs.Writes c x →
      ReflTransGen (H.push s T).toAbs.rel c (H.nextId s) →
      ∃ c', (⟨H.nextId s, x, c'⟩ : Anchor κ) ∈ candidates T σ.anchors
        (σ.prev s ++ (newReads H T).map Prod.snd) (H.nextId s) ∧ c'.sid = c.sid ∧
          c.idx ≤ c'.idx := by
    intro c hw hc
    rcases reflTransGen_iff_eq_or_transGen.mp hc with heq | hc
    · subst heq
      exact ⟨_, mem_candidates.mpr ⟨rfl, Or.inl ⟨rfl, writes_push_new.mp hw⟩⟩, rfl, Nat.le_refl _⟩
    · rcases (transGen_rel_push h).mp hc with hc | ⟨⟨p, hp, hcp⟩, -⟩
      · obtain ⟨y, -, hy⟩ := TransGen.tail'_iff.mp hc
        exact absurd (mem_of_rel hy).2 (nextId_notMem H s)
      · obtain ⟨p', hp', hpp⟩ := inv.exists_parent hp
        have hr : ReflTransGen H.toAbs.rel c p' := by
          rcases hpp with rfl | hpp
          · exact hcp
          · exact hcp.tail (Or.inl hpp)
        have hw' := (writes_push_of_ne (ne_nextId_of_mem (reflTransGen_rel_mem hcp hp.mem))).mp hw
        obtain ⟨c', hc', hs, hle⟩ := exists_anchor hw' hr
        exact ⟨c', mem_candidates.mpr ⟨rfl, Or.inr ⟨p', hp', (inv.anchors _).mpr
          ⟨live_of_mem_prev_append hlive hp', hc'⟩⟩⟩, hs, hle⟩
  rw [mem_newAnchors]
  constructor
  · rintro ⟨hc, hmax⟩
    obtain rfl : u = H.nextId s := (mem_candidates.mp hc).1
    obtain ⟨h₁, h₂⟩ := hsound a hc
    refine ⟨rfl, h₁, h₂, fun c hs hw hcr => ?_⟩
    obtain ⟨c', hc', hs', hle⟩ := hcompl c hw hcr
    exact Nat.le_trans hle (hmax _ hc' rfl (hs'.trans hs))
  · rintro ⟨hu, h₁, h₂, h₃⟩
    change u = H.nextId s at hu
    subst hu
    obtain ⟨c', hc', hs', hle⟩ := hcompl a h₁ h₂
    obtain ⟨hw', hr'⟩ := hsound c' hc'
    have hle' := h₃ c' hs' hw' hr'
    obtain rfl : c' = a := congrArg₂ TxnId.mk hs' (Nat.le_antisymm hle' hle)
    refine ⟨hc', fun e' he' hk hs => ?_⟩
    obtain ⟨u', x', c⟩ := e'
    obtain rfl : u' = H.nextId s := (mem_candidates.mp he').1
    obtain rfl : x' = x := hk
    obtain ⟨hw, hr⟩ := hsound c he'
    exact h₃ c hs hw hr

/--
**The step.** Let the invariant hold, and let the level be RC, RA, or CC. Let the arrival satisfy
`GoodArrival`, and let the writers of its external reads be live. Then the invariant holds after
`update` for the history with the new transaction.
-/
theorem update (hI : I ≤ .cc) (h : GoodArrival H s T)
    (hlive : ∀ w ∈ (newReads H T).map Prod.snd, w ∈ σ.live) :
    Inv I (H.push s T) (Staleness.update I d σ s T (newReads H T)) := by
  have ht := inv.newId_eq s
  have hnot := nextId_notMem H s
  -- the closure with the new edges on the kept set and the new transaction
  have hspec := FinRel.addEdges_spec (r := H.toAbs.saturation I)
    (S := {u | u ∈ σ.kept ∨ u = H.nextId s}) (R := σ.reach) (c := σ.violation)
    (E := newEdges I σ.anchors (σ.prev s) (newReads H T) (H.nextId s)) (by
      rw [inv.reach]
      funext a b
      refine propext ⟨fun ⟨ha, hb, hab⟩ => ⟨Or.inl ha, Or.inl hb, hab⟩, ?_⟩
      rintro ⟨ha, hb, hab⟩
      obtain ⟨c, hac, -⟩ := TransGen.head'_iff.mp hab
      obtain ⟨c', -, hcb⟩ := TransGen.tail'_iff.mp hab
      exact ⟨ha.resolve_right fun e => hnot (e ▸ (mem_of_saturation hac).1),
        hb.resolve_right fun e => hnot (e ▸ (mem_of_saturation hcb).2), hab⟩)
    inv.violation (fun p hp => newEdges_kept hlive hp)
  have hclosure := inv.transGen_newEdges (s := s) hI hlive
  rw [← saturation_push hI h] at hclosure
  refine ⟨?_, acyclic_rel_push h inv.acyclic, ?_, ?_, ?_, ?_, ?_⟩
  · -- each external read has a writer
    intro u hu kv hkv
    rcases mem_push.mp (mem_ids.mp hu) with hu | rfl
    · rw [txn_push_of_mem s T hu] at hkv
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (inv.resolved u (mem_ids.mpr hu) kv hkv)
      rw [writer?_of_le (le_push H s T) h.diff hw]
      rfl
    · rw [txn_push_nextId] at hkv
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (h.reads kv hkv)
      rw [writer?_of_le (le_push H s T) h.diff hw]
      rfl
  · -- the versions
    intro e he
    rcases List.mem_append.mp (mem_of_mem_trim he) with he | he
    · obtain ⟨h₁, h₂⟩ := mem_newVersions.mp he
      rw [ht] at h₂
      rw [h₂, txn_push_nextId]
      exact ⟨mem_push.mpr (Or.inr rfl), h₁⟩
    · obtain ⟨h₁, h₂⟩ := inv.versions e he
      rw [txn_push_of_mem s T h₁]
      exact ⟨mem_push.mpr (Or.inl h₁), h₂⟩
  · -- the last transactions
    intro u
    change u ∈ newId s (σ.prev s) :: _ ↔ _
    rw [ht, List.mem_cons, List.mem_filter, inv.lasts, decide_eq_true_eq, mem_push, session_push]
    by_cases hs : u.sid = s
    · obtain ⟨s', i⟩ := u
      change s' = s at hs
      subst hs
      simp only [nextId, TxnId.mk.injEq, true_and, not_true_eq_false, and_false, or_false,
        ite_true, List.length_append, List.length_singleton, mem_def, Nat.add_right_cancel_iff,
        ne_eq]
      omega
    · have hne : u ≠ H.nextId s := fun e => hs (congrArg TxnId.sid e)
      simp [hs, hne]
  · -- the anchors
    intro e
    rw [mem_anchors_update, ht, inv.mem_newAnchors_iff h hlive]
    constructor
    · rintro (⟨hn, hA⟩ | ⟨hA, hl⟩)
      · refine ⟨?_, hA⟩
        rw [hn, ← ht]
        exact newId_mem_live
      · have hA := (inv.anchors e).mp hA
        exact ⟨hl, (isAnchor_push_of_ne h (inv.live_mem hA.1)).mpr hA.2⟩
    · rintro ⟨hl, hA⟩
      rcases live_update hl with hn | hl'
      · exact Or.inl ⟨hn.trans ht, hA⟩
      · exact Or.inr ⟨(inv.anchors e).mpr
          ⟨hl', (isAnchor_push_of_ne h (inv.live_mem hl')).mp hA⟩, hl⟩
  · -- the closure
    funext a b
    refine propext (mem_reach_update.trans ?_)
    rw [ht, FinRel.mem_iff_of_toRel_eq_restrict hspec.1, ← hclosure]
    refine and_congr_right fun ha => and_congr_right fun hb => ?_
    exact ⟨fun hab => hab.2.2, fun hab => ⟨ht ▸ kept_update ha, ht ▸ kept_update hb, hab⟩⟩
  · -- the cycle flag
    change (FinRel.addEdges (σ.reach, σ.violation)
      (newEdges I σ.anchors (σ.prev s) (newReads H T) (newId s (σ.prev s)))).2 = false ↔ _
    rw [ht, hspec.2, acyclic_iff, acyclic_iff, hclosure]

end Inv

end IsolationMonitoring.Staleness
