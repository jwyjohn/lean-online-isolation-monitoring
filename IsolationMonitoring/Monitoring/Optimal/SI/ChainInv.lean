module

public import IsolationMonitoring.Monitoring.Optimal.SI.ChainLevel
public import IsolationMonitoring.Monitoring.Optimal.SI.ChainOrder
public import IsolationMonitoring.Monitoring.Optimal.SI.ChainState

/-!
# The meaning of a state of the chain checker

* `Chain.Slot H σ x w` relates the entry `x` to its writer `w`.
* `Chain.Inv H σ lab` relates a state to a history and labels of its transactions.
* `Chain.Inv.sat` constructs a commit order for SER from these labels.
* `Chain.Inv.lt_co` shows that each commit order for SER respects the order of the versions.
* `Chain.Inv.roots` gives the order of two chains from the order of two of their writers.
-/

@[expose] public section

namespace IsolationMonitoring.Chain

open History Relation

variable {ν : Type} [DecidableEq ν] {H : History Unit ν} {σ : Core ν}
  {lab : TxnId → Option (ν × ℕ)} {co : TxnId → TxnId → Prop}
  {w t u v : TxnId} {x y : ν × ℕ} {r q : ν} {d i : ℕ}

/-- The writer `w` wrote the version with entry `x`. -/
def Slot (H : History Unit ν) (σ : Core ν) (x : ν × ℕ) (w : TxnId) : Prop :=
  ∃ c, σ.ver c = some x ∧ H.writer? () c = some w

theorem Slot.mem (h : Slot H σ x w) : w ∈ H := by
  obtain ⟨_, _, hw⟩ := h
  exact mem_of_writer? hw

theorem Slot.writes (h : Slot H σ x w) : H.toAbs.Writes w () := by
  obtain ⟨_, _, hw⟩ := h
  exact Txn.writes_of_lastWrite (lastWrite_of_writer? hw)

theorem Slot.eq_entry (h : Slot H σ x w) (h' : Slot H σ y w) : x = y := by
  obtain ⟨c, hc, hw⟩ := h
  obtain ⟨b, hb, hw'⟩ := h'
  obtain rfl := Option.some.inj ((lastWrite_of_writer? hw).symm.trans (lastWrite_of_writer? hw'))
  exact Option.some.inj (hc.symm.trans hb)

theorem Slot.eq_writer (h : Slot H σ x w) (h' : Slot H σ x t) (wf : σ.WF) : w = t := by
  obtain ⟨c, hc, hw⟩ := h
  obtain ⟨b, hb, ht⟩ := h'
  obtain rfl := wf.ver_inj hc hb
  exact Option.some.inj (hw.symm.trans ht)

/-- The writer of the value `r` commits before the writer of the value `q`. -/
def Earlier (H : History Unit ν) (co : TxnId → TxnId → Prop) (r q : ν) : Prop :=
  ∃ u v, H.writer? () r = some u ∧ H.writer? () q = some v ∧ co u v

theorem Earlier.trans [IsTrans TxnId co] {p : ν} (h : Earlier H co p r) (h' : Earlier H co r q) :
    Earlier H co p q := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  obtain ⟨b', c, hb', hc, hbc⟩ := h'
  obtain rfl := Option.some.inj (hb.symm.trans hb')
  exact ⟨a, c, ha, hc, IsTrans.trans _ _ _ hab hbc⟩

/-- The state describes the versions, the order of the chains and the progress of each
session. The labels give positions for a commit order for SER. -/
structure Inv (H : History Unit ν) (σ : Core ν) (lab : TxnId → Option (ν × ℕ)) : Prop where
  /-- The state is well-formed. -/
  wf : σ.WF
  /-- The versions are exactly the values with a writer. -/
  ver : ∀ c, (σ.ver c).isSome ↔ (H.writer? () c).isSome
  /-- The writer of a version has an even position. -/
  writer : ∀ {r d w}, Slot H σ (r, d) w → lab w = some (r, 2 * d)
  /-- A reader has the next position, or the next even position if it writes. -/
  reader : ∀ {r d w t}, Slot H σ (r, d) w → H.toAbs.wrK () w t →
    lab t = some (r, 2 * d + if ((H.txn t).lastWrite ()).isSome then 2 else 1)
  /-- Each writer after the first reads the preceding version of its chain. -/
  parent : ∀ {r d w}, Slot H σ (r, d + 1) w → ∃ p, Slot H σ (r, d) p ∧ H.toAbs.wrK () p w
  /-- A session moves forward or stays at the same position. -/
  session : ∀ {u v}, H.so u v → LabLe σ.before (lab u) (lab v)
  /-- The current version bounds all labels of its session. -/
  bound : ∀ {t}, t ∈ H → LabLe σ.before (lab t) (σ.bound t.sid)
  /-- A transaction in the session wrote or read the current version. -/
  current : ∀ {s x}, σ.cur s = some x →
    ∃ w t, Slot H σ x w ∧ t ∈ H ∧ t.sid = s ∧ (w = t ∨ H.toAbs.wrK () w t)
  /-- Each commit order for SER respects the order of the chains. -/
  before : ∀ {co}, IsCommitOrder .ser H.toAbs co →
    ∀ {r q}, σ.before r q = true → Earlier H co r q

namespace Inv

theorem slot (h : Inv H σ lab) {c : ν} (hc : σ.ver c = some x) : ∃ w, Slot H σ x w := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((h.ver c).mp (by simp [hc]))
  exact ⟨w, c, hc, hw⟩

theorem of_writes (h : Inv H σ lab) (hd : H.Differentiated) (hw : H.toAbs.Writes w ()) :
    ∃ r d, Slot H σ (r, d) w := by
  obtain ⟨c, hc⟩ := exists_writer_of_writes hd hw
  obtain ⟨⟨r, d⟩, he⟩ := Option.isSome_iff_exists.mp ((h.ver c).mpr (by simp [hc]))
  exact ⟨r, d, c, he, hc⟩

/-- For a differentiated history with the invariant, the labels give a commit order for SER.
The proof extends the order of the chains and uses a total extension of session order
to resolve ties. -/
theorem sat (h : Inv H σ lab) (hd : H.Differentiated) : H ⊨ .ser := by
  let b := fun r q => σ.before r q = true
  have : IsStrictOrder ν b :=
    { irrefl := fun r hr => by simp [b, h.wf.before_irrefl] at hr
      trans := fun _ _ _ h₁ h₂ => h.wf.before_trans h₁ h₂ }
  have : IsStrictOrder TxnId H.so :=
    { irrefl := so_irrefl, trans := fun _ _ _ => so_trans }
  obtain ⟨blt, hb, hblt⟩ := Acyclic.exists_strictTotalOrder
    (acyclic_of_le_strictOrder (r := b) le_rfl)
  obtain ⟨tie, ht, htie⟩ := Acyclic.exists_strictTotalOrder
    (acyclic_of_le_strictOrder (r := H.so) le_rfl)
  have hl : ∀ {w r p}, H.toAbs.Writes w () → lab w = some (r, p) →
      ∃ d, Slot H σ (r, d) w ∧ p = 2 * d := by
    intro w r p hw he
    obtain ⟨q, d, hs⟩ := h.of_writes hd hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans (h.writer hs)))
    exact ⟨d, hs, rfl⟩
  refine ⟨lexCo blt tie lab, isCommitOrder_ser_of_labels ?_ ?_ ?_
    (fun _ _ _ => toAbs_writes_of_wrK) ?_ ?_⟩
  · rintro u v (hs | hr)
    · have le := h.session hs
      have t := htie u v hs
      cases hu : lab u with
      | none =>
        cases hv : lab v with
        | none => exact (lexCo_of_none_none hu hv).mpr t
        | some y => exact lexCo_of_none_some hu hv
      | some x =>
        cases hv : lab v with
        | none => rw [hu, hv] at le; exact le.elim
        | some y =>
          rw [hu, hv] at le
          rw [lexCo_of_some hu hv]
          rcases le with ⟨e, le⟩ | lt
          · exact Or.inr ⟨e, (Nat.lt_or_eq_of_le le).imp_right fun eq => ⟨eq, t⟩⟩
          · exact Or.inl (hblt _ _ lt)
    · obtain ⟨⟨⟩, hr⟩ := AbsHistory.wr_iff.mp hr
      obtain ⟨r, d, hw⟩ := h.of_writes hd (toAbs_writes_of_wrK hr)
      rw [lexCo_of_some (h.writer hw) (h.reader hw hr)]
      exact Or.inr ⟨rfl, Or.inl (by split <;> omega)⟩
  · rintro w ⟨⟩ hw
    obtain ⟨r, d, hs⟩ := h.of_writes hd hw
    exact ⟨r, d, h.writer hs⟩
  · rintro w t ⟨⟩ hw ht he
    obtain ⟨r, d, hs⟩ := h.of_writes hd hw
    obtain ⟨i, ht', hi⟩ := hl ht (he.symm.trans (h.writer hs))
    obtain rfl : d = i := by omega
    exact hs.eq_writer ht' h.wf
  · rintro ⟨⟩ w t r p hr he ht
    obtain ⟨d, hs, rfl⟩ := hl (toAbs_writes_of_wrK hr) he
    simpa [Txn.lastWrite_isSome.mpr ht] using h.reader hs hr
  · rintro ⟨⟩ w t r p hr he ht
    obtain ⟨d, hs, rfl⟩ := hl (toAbs_writes_of_wrK hr) he
    have hn : ¬ ((H.txn t).lastWrite ()).isSome := fun h => ht (Txn.lastWrite_isSome.mp h)
    simpa [hn] using h.reader hs hr

/-- The writers of a chain commit in the order of their indices. -/
theorem index_co (h : Inv H σ lab) (hc : IsCommitOrder .ser H.toAbs co)
    (hu : Slot H σ (r, i) u) (hv : Slot H σ (r, d) v) (hi : i < d) : co u v := by
  have := hc.strictTotal
  induction d generalizing v with
  | zero => omega
  | succ d ih =>
    obtain ⟨p, hp, hr⟩ := h.parent hv
    have hpv := hc.rel_le _ _ (Or.inr hr.wr)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact IsTrans.trans _ _ _ (ih hp hi) hpv
    · rwa [hu.eq_writer hp h.wf]

/-- The first writer of the chain is the given writer or commits before it. -/
theorem first (h : Inv H σ lab) (hc : IsCommitOrder .ser H.toAbs co)
    (hu : Slot H σ (r, i) u) :
    ∃ w, H.writer? () r = some w ∧ (w = u ∨ co w u) := by
  obtain ⟨c, he, hcu⟩ := hu
  have hroot := h.wf.ver_root_some he
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((h.ver r).mp (by simp [hroot]))
  have hs : Slot H σ (r, 0) w := ⟨r, hroot, hw⟩
  refine ⟨w, hw, ?_⟩
  cases i with
  | zero => exact Or.inl (hs.eq_writer ⟨c, he, hcu⟩ h.wf)
  | succ i => exact Or.inr (h.index_co hc hs ⟨c, he, hcu⟩ (Nat.succ_pos _))

/-- A writer of a different chain that commits before a version commits before the
first version of its chain. -/
theorem before_first (h : Inv H σ lab) (hc : IsCommitOrder .ser H.toAbs co)
    (hu : Slot H σ (r, i) u) (hv : Slot H σ (q, d) v) (hne : r ≠ q) (huv : co u v) :
    ∃ w, H.writer? () q = some w ∧ co u w := by
  induction d generalizing v with
  | zero =>
    obtain ⟨c, he, hw⟩ := hv
    rw [h.wf.ver_root he] at hw
    exact ⟨v, hw, huv⟩
  | succ d ih =>
    obtain ⟨p, hp, hr⟩ := h.parent hv
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
    have hup : u ≠ p := by
      rintro rfl
      exact hne (Prod.mk.inj (hu.eq_entry hp)).1
    exact ih hp (hc.ax v j () p u hj hup hu.writes huv)

/-- The order of writers of different chains gives the order of their first versions. -/
theorem roots (h : Inv H σ lab) (hc : IsCommitOrder .ser H.toAbs co)
    (hu : Slot H σ x u) (hv : Slot H σ y v) (hne : x.1 ≠ y.1) (huv : co u v) :
    Earlier H co x.1 y.1 := by
  have := hc.strictTotal
  obtain ⟨a, ha, hu'⟩ := h.first hc (r := x.1) (i := x.2) hu
  obtain ⟨b, hb, hub⟩ := h.before_first hc (r := x.1) (i := x.2) (q := y.1) (d := y.2)
    hu hv hne huv
  refine ⟨a, b, ha, hb, ?_⟩
  rcases hu' with rfl | ha'
  · exact hub
  · exact IsTrans.trans _ _ _ ha' hub

/-- If the state orders two versions, each commit order for SER orders their writers this way. -/
theorem lt_co (h : Inv H σ lab) (hc : IsCommitOrder .ser H.toAbs co)
    (hu : Slot H σ x u) (hv : Slot H σ y v) (hlt : σ.lt x y = true) : co u v := by
  have := hc.strictTotal
  rcases Core.lt_iff.mp hlt with ⟨e, hlt⟩ | ⟨hne, hb⟩
  · obtain ⟨r, i⟩ := x
    obtain ⟨q, d⟩ := y
    change r = q at e
    subst q
    exact h.index_co hc hu hv hlt
  · by_contra hn
    have hvu : co v u := by
      by_contra hn'
      have e := Std.Trichotomous.trichotomous (r := co) u v hn hn'
      subst v
      exact hne (congrArg Prod.fst (hu.eq_entry hv))
    obtain ⟨a, b, ha, hb', hab⟩ := (h.before hc hb).trans (h.roots hc hv hu hne.symm hvu)
    obtain rfl := Option.some.inj (ha.symm.trans hb')
    exact Std.Irrefl.irrefl a hab

end Inv

end IsolationMonitoring.Chain
