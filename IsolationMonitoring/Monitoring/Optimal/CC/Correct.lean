module

public import IsolationMonitoring.Monitoring.GoodArrival
public import IsolationMonitoring.Monitoring.Prefix
public import IsolationMonitoring.Monitoring.Optimal.EraseReads
public import IsolationMonitoring.Monitoring.Optimal.CC.Model

/-!
# The checker for CC with one key is correct

This file proves that the online checker `Optimal.CC.OneKey.checker` gives the exact verdict for
causal consistency (CC) after each input without a late writer (`Admissible.noLateWriter`). The
key type is `Unit`. The values have decidable equality.

The proof has two parts. After a successful run on a writer-first input, the state describes
the saturated relation of CC (`Optimal.CC.OneKey.Inv`). The proof uses the locality of saturation
(`Staleness.saturation_push`). An input without a late writer and the same input without the
external reads that have no writer give the same state and the same abstract history.

## Main definitions

* `Optimal.CC.OneKey.Inv l σ`: the state `σ` describes the saturated relation of CC of the history
  of `l`.
* `Optimal.CC.OneKey.Graph.WF σ`: the order of the state is irreflexive and relates only versions,
  and the current version of each session is a version.

## Main statements

* `Optimal.CC.OneKey.step_spec`: let `l ++ [a]` be writer-first. Assume acyclic CC saturation on
  `l` and `Inv l σ`. The step gives `none` exactly when the new saturated relation has a cycle.
  On success the new state describes the new relation.
* `Optimal.CC.OneKey.run_spec`: the state after a writer-first input.
* `Optimal.CC.OneKey.monitors_writerFirst`: the checker is correct for CC on writer-first inputs.
* `Optimal.CC.OneKey.run_eraseUnresolved`: the removal of the external reads without a writer
  does not change the state.
* `Optimal.CC.OneKey.monitors`: **the checker is correct for CC on the inputs without a late
  writer.**
* `Optimal.CC.OneKey.ver_run`, `Optimal.CC.OneKey.cur_run`, `Optimal.CC.OneKey.wf_run`: after a
  successful run the versions are the last writes. Each session with a current version occurs
  in the input. On `Admissible.noLateWriter`, the resulting graph satisfies `Graph.WF`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.OneKey

open History Relation Staleness

variable {ν : Type} [DecidableEq ν] {l : List (Arrival Unit ν)} {a : Arrival Unit ν}
  {σ : Graph ν}

/-- The state `σ` describes the saturated relation of CC of the history of `l`. -/
def Inv (l : List (Arrival Unit ν)) (σ : Graph ν) : Prop :=
  Model ((ofTrace l).writer? ()) ((ofTrace l).toAbs.saturation .cc) (ofTrace l).toAbs.rel
    (fun s t => t ∈ ofTrace l ∧ t.sid = s) σ

/-! ### The new edges of one arrival -/

/-- The writers of the external reads of the arrival `a` after the input `l`. -/
def Src (l : List (Arrival Unit ν)) (a : Arrival Unit ν) (p : TxnId) : Prop :=
  ∃ v, ((), v) ∈ a.txn.extReads ∧ (ofTrace l).writer? () v = some p

/-- The transactions with an edge of `so ∪ wr` into the new transaction: the transactions of its
session and the writers of its external reads. -/
def Par (l : List (Arrival Unit ν)) (a : Arrival Unit ν) (p : TxnId) : Prop :=
  (p ∈ ofTrace l ∧ p.sid = a.sid) ∨ Src l a p

/-- The inferred edges that the new transaction gives: from each writer before the new
transaction to each different writer of an external read. -/
def Extra (l : List (Arrival Unit ν)) (a : Arrival Unit ν) (x y : TxnId) : Prop :=
  Src l a y ∧ x ≠ y ∧ (∃ v, (ofTrace l).writer? () v = some x) ∧
    ∃ p, Par l a p ∧ ReflTransGen (ofTrace l).toAbs.rel x p

theorem mem_newReads_iff {p : TxnId} :
    p ∈ (newReads (ofTrace l) a.txn).map Prod.snd ↔ Src l a p := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    obtain ⟨kv, hkv, hkx⟩ := List.mem_filterMap.mp hx
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hkx
    exact ⟨kv.2, hkv, hw⟩
  · rintro ⟨v, hv, hp⟩
    exact List.mem_map.mpr ⟨((), p), List.mem_filterMap.mpr ⟨((), v), hv, by simp [resolve, hp]⟩,
      rfl⟩

theorem parent_iff {p : TxnId} :
    Parent (ofTrace l) a.sid (newReads (ofTrace l) a.txn) p ↔ Par l a p :=
  or_congr Iff.rfl mem_newReads_iff

theorem goodArrival (hw : Admissible.writerFirst (l ++ [a])) :
    GoodArrival (ofTrace l) a.sid a.txn := by
  obtain ⟨hw₀, hd, -, hreads⟩ := Admissible.writerFirst_concat_iff.mp hw
  rw [ofTrace_concat] at hd
  exact ⟨hd, hw₀.readsResolved, hreads⟩

/-- The saturated relation after one more arrival of a writer-first input: the old relation, the
inferred edges `Extra`, and the edges from the parents into the new transaction. -/
theorem saturation_concat (hw : Admissible.writerFirst (l ++ [a])) :
    (ofTrace (l ++ [a])).toAbs.saturation .cc =
      ((ofTrace l).toAbs.saturation .cc ⊔ Extra l a) ⊔
        fun x y => Par l a x ∧ y = (ofTrace l).nextId a.sid := by
  have hd₀ : (ofTrace l).Differentiated :=
    (hw.of_prefix (List.prefix_append l [a])).differentiated
  rw [ofTrace_concat]
  change ((ofTrace l).push a.sid a.txn).toAbs.saturation .cc = _
  rw [saturation_push (le_refl _) (goodArrival hw)]
  funext x y
  refine propext ?_
  constructor
  · rintro (h | ⟨hp, rfl⟩ | ⟨j, k, hj, hne, hwk, p, hp, hxp⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨parent_iff.mp hp, rfl⟩
    · refine Or.inl (Or.inr ⟨?_, hne, exists_writer_of_writes hd₀ hwk, p, parent_iff.mp hp, hxp⟩)
      exact mem_newReads_iff.mp (List.mem_map.mpr ⟨(k, y), List.mem_of_getElem? hj, rfl⟩)
  · rintro ((h | ⟨hy, hne, ⟨v, hv⟩, p, hp, hxp⟩) | ⟨hp, rfl⟩)
    · exact Or.inl h
    · obtain ⟨⟨k, y'⟩, hmem, rfl⟩ := List.mem_map.mp (mem_newReads_iff.mpr hy)
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hmem
      exact Or.inr (Or.inr ⟨j, k, hj, hne, Txn.writes_of_lastWrite (lastWrite_of_writer? hv), p,
        parent_iff.mpr hp, hxp⟩)
    · exact Or.inr (Or.inl ⟨parent_iff.mpr hp, rfl⟩)

/-- Two values with the same writer for the single key are equal. -/
theorem value_eq_of_writer?_eq_some (H : History Unit ν) (x y : ν) (u : TxnId)
    (hx : H.writer? () x = some u) (hy : H.writer? () y = some u) : x = y :=
  Option.some.inj ((lastWrite_of_writer? hx).symm.trans (lastWrite_of_writer? hy))

theorem src_ne_nextId {p : TxnId} (h : Src l a p) : p ≠ (ofTrace l).nextId a.sid := by
  obtain ⟨v, -, hv⟩ := h
  exact ne_nextId_of_mem (mem_of_writer? hv)

theorem par_ne_nextId {p : TxnId} (h : Par l a p) : p ≠ (ofTrace l).nextId a.sid :=
  h.elim (fun h => ne_nextId_of_mem h.1) src_ne_nextId

/-- The inferred edges of an arrival that reads two different versions have a cycle. -/
theorem not_acyclic_of_two_src {w₁ w₂ : TxnId} (h₁ : Src l a w₁) (h₂ : Src l a w₂)
    (hne : w₁ ≠ w₂) : ¬ Acyclic ((ofTrace l).toAbs.saturation .cc ⊔ Extra l a) := by
  intro hacyc
  have e : ∀ {u v}, Src l a u → Src l a v → u ≠ v → Extra l a u v := by
    intro u v hu hv huv
    obtain ⟨x, hxm, hx⟩ := hu
    exact ⟨hv, huv, ⟨x, hx⟩, u, Or.inr ⟨x, hxm, hx⟩, ReflTransGen.refl⟩
  have e₁ : ((ofTrace l).toAbs.saturation .cc ⊔ Extra l a) w₁ w₂ := Or.inr (e h₁ h₂ hne)
  have e₂ : ((ofTrace l).toAbs.saturation .cc ⊔ Extra l a) w₂ w₁ := Or.inr (e h₂ h₁ hne.symm)
  exact acyclic_iff.mp hacyc w₁ ((TransGen.single e₁).tail e₂)

/-- If the arrival has one source `w`, the inferred edges and the edge `Link` give the same
transitive closure. -/
theorem transGen_extra_eq_link (inv : Inv l σ) {t : ν} {w : TxnId}
    (ht : (ofTrace l).writer? () t = some w) (hsrc : ∀ p, Src l a p ↔ p = w) :
    TransGen ((ofTrace l).toAbs.saturation .cc ⊔ Extra l a) =
      TransGen ((ofTrace l).toAbs.saturation .cc ⊔
        Link σ ((ofTrace l).writer? ()) a.sid t w) := by
  have hrel : ∀ {x y}, ReflTransGen (ofTrace l).toAbs.rel x y →
      ReflTransGen ((ofTrace l).toAbs.saturation .cc) x y :=
    fun h => ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ h
  refine transGen_eq_of_le ?_ ?_
  · rintro x y (h | ⟨hy, hne, ⟨v, hv⟩, p, hp, hxp⟩)
    · exact TransGen.single (Or.inl h)
    · obtain rfl : y = w := (hsrc y).mp hy
      have hmono : ∀ {x z}, ReflTransGen ((ofTrace l).toAbs.saturation .cc) x z →
          ReflTransGen ((ofTrace l).toAbs.saturation .cc ⊔
            Link σ ((ofTrace l).writer? ()) a.sid t y) x z :=
        fun h => ReflTransGen.mono le_sup_left _ _ h
      have hdirect : ∀ {z}, ReflTransGen ((ofTrace l).toAbs.saturation .cc) x z → z = y →
          TransGen ((ofTrace l).toAbs.saturation .cc ⊔
            Link σ ((ofTrace l).writer? ()) a.sid t y) x y := by
        rintro z h rfl
        rcases reflTransGen_iff_eq_or_transGen.mp h with e | h
        · exact absurd e.symm hne
        · exact TransGen.mono le_sup_left _ _ h
      rcases hp with ⟨hpm, hps⟩ | hp
      · cases hcur : σ.cur a.sid with
        | none => exact absurd (hrel hxp) (inv.curNone a.sid hcur p ⟨hpm, hps⟩ v x hv)
        | some m =>
          obtain ⟨wm, hwm, -, hmax⟩ := inv.curSome a.sid m hcur
          have hxm := hmax p ⟨hpm, hps⟩ v x hv (hrel hxp)
          by_cases hmt : m = t
          · subst hmt
            exact hdirect hxm (Option.some.inj (hwm.symm.trans ht))
          · exact TransGen.tail' (hmono hxm) (Or.inr ⟨rfl, m, hcur, hmt, hwm⟩)
      · exact hdirect (hrel hxp) ((hsrc p).mp hp)
  · rintro x y (h | ⟨rfl, m, hcur, hmt, hx⟩)
    · exact TransGen.single (Or.inl h)
    · obtain ⟨wm, hwm, ⟨p, hp, hwp⟩, -⟩ := inv.curSome a.sid m hcur
      obtain rfl : wm = x := Option.some.inj (hwm.symm.trans hx)
      refine TransGen.single (Or.inr
        ⟨(hsrc y).mpr rfl, fun e => hmt ?_, ⟨m, hx⟩, p, Or.inl hp, hwp⟩)
      exact value_eq_of_writer?_eq_some _ m t y (e ▸ hx) ht

/-! ### One step -/

/-- The last step of the proof: the new transaction with its optional write. -/
theorem inv_concat_of_model (hw : Admissible.writerFirst (l ++ [a])) {σ₁ : Graph ν}
    {mem₁ : ℕ → TxnId → Prop}
    (M : Model ((ofTrace l).writer? ()) ((ofTrace l).toAbs.saturation .cc ⊔ Extra l a)
      (ofTrace l).toAbs.rel mem₁ σ₁)
    (hmem : ∀ x, mem₁ a.sid x ↔ Par l a x)
    (hmem' : ∀ s' x, s' ≠ a.sid → (mem₁ s' x ↔ x ∈ ofTrace l ∧ x.sid = s')) :
    Inv (l ++ [a]) (σ₁.writeOpt a.sid (a.txn.lastWrite ())) := by
  obtain ⟨hw₀, hd, -, -⟩ := Admissible.writerFirst_concat_iff.mp hw
  have hgood := goodArrival hw
  have hpush : ofTrace (l ++ [a]) = (ofTrace l).push a.sid a.txn := ofTrace_concat l a
  have hPar : (fun x y => Par l a x ∧ y = (ofTrace l).nextId a.sid) =
      fun x y => mem₁ a.sid x ∧ y = (ofTrace l).nextId a.sid := by
    funext x y
    rw [hmem]
  unfold Inv
  rw [saturation_concat hw, hPar]
  refine M.push (value_eq_of_writer?_eq_some _) (a.txn.lastWrite ())
    (fun _ _ h => Or.inl (Or.inl h))
    ?_ ?_ ?_ (fun x u hu => ne_nextId_of_mem (mem_of_writer? hu)) ?_ ?_ ?_ ?_ ?_ ?_
    (writer?_ofTrace_concat hd ())
  · rintro x (h | ⟨-, -, ⟨v, hv⟩, -⟩)
    · exact nextId_notMem _ _ (mem_of_saturation h).1
    · exact nextId_notMem _ _ (mem_of_writer? hv)
  · rintro x (h | ⟨hs, -⟩)
    · exact nextId_notMem _ _ (mem_of_saturation h).2
    · exact src_ne_nextId hs rfl
  · intro s' h
    by_cases hss : s' = a.sid
    · subst hss
      exact par_ne_nextId ((hmem _).mp h) rfl
    · exact nextId_notMem _ _ ((hmem' s' _ hss).mp h).1
  · intro c hc
    rw [Admissible.writer?_ofTrace_eq_none_iff]
    exact fun b hb hbv => (differentiated_ofTrace_concat_iff.mp hd).2 b hb () c hbv hc
  · intro x y h
    rw [hpush]
    exact (rel_push hgood).mpr (Or.inl h)
  · intro p hp
    rw [hpush]
    exact (rel_push hgood).mpr (Or.inr ⟨parent_iff.mpr ((hmem p).mp hp), rfl⟩)
  · rintro s' t ⟨ht, rfl⟩
    rw [hpush] at ht
    rcases mem_push.mp ht with ht | rfl
    · by_cases hss : t.sid = a.sid
      · exact Or.inr (hss ▸ (hmem t).mpr (Or.inl ⟨ht, hss⟩))
      · exact Or.inr ((hmem' t.sid t hss).mpr ⟨ht, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
  · intro s' t hss h
    obtain ⟨ht, hts⟩ := (hmem' s' t hss).mp h
    rw [hpush]
    exact ⟨mem_push.mpr (Or.inl ht), hts⟩
  · rw [hpush]
    exact ⟨mem_push.mpr (Or.inr rfl), rfl⟩

/-- The new saturated relation is acyclic if and only if the old relation with the inferred edges
is acyclic. -/
theorem acyclic_concat_iff (hw : Admissible.writerFirst (l ++ [a])) :
    Acyclic ((ofTrace (l ++ [a])).toAbs.saturation .cc) ↔
      Acyclic ((ofTrace l).toAbs.saturation .cc ⊔ Extra l a) := by
  rw [saturation_concat hw]
  refine ⟨fun h => Acyclic.mono le_sup_left h, fun h => ?_⟩
  refine acyclic_sup_of_no_out h (fun _ _ h => h.2) ?_ fun b h => par_ne_nextId h.1 rfl
  rintro b (h | ⟨-, -, ⟨v, hv⟩, -⟩)
  · exact nextId_notMem _ _ (mem_of_saturation h).1
  · exact nextId_notMem _ _ (mem_of_writer? hv)

/-- The values of the external reads of a writer-first arrival are versions of the state. -/
theorem filter_ver_eq (hw : Admissible.writerFirst (l ++ [a])) (inv : Inv l σ) :
    (a.txn.extReads.map Prod.snd).filter σ.ver = a.txn.extReads.map Prod.snd := by
  obtain ⟨-, -, -, hreads⟩ := Admissible.writerFirst_concat_iff.mp hw
  refine List.filter_eq_self.mpr fun v hv => ?_
  obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hv
  exact (inv.ver kv.2).mpr (hreads kv hkv)

theorem src_iff_mem {p : TxnId} :
    Src l a p ↔ ∃ v ∈ a.txn.extReads.map Prod.snd, (ofTrace l).writer? () v = some p := by
  constructor
  · rintro ⟨v, hv, hp⟩
    exact ⟨v, List.mem_map.mpr ⟨((), v), hv, rfl⟩, hp⟩
  · rintro ⟨v, hv, hp⟩
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hv
    exact ⟨kv.2, hkv, hp⟩

/--
**One step.** Let `l ++ [a]` be writer-first, let the saturated relation of CC of `l` be acyclic,
and let the state `σ` describe it. Then the step gives `none` if and only if the new saturated
relation has a cycle. If not, the new state describes the new relation.
-/
theorem step_spec (hw : Admissible.writerFirst (l ++ [a]))
    (hs : Acyclic ((ofTrace l).toAbs.saturation .cc)) (inv : Inv l σ) :
    (σ.step a = none → ¬ Acyclic ((ofTrace (l ++ [a])).toAbs.saturation .cc)) ∧
      ∀ σ', σ.step a = some σ' →
        Acyclic ((ofTrace (l ++ [a])).toAbs.saturation .cc) ∧ Inv (l ++ [a]) σ' := by
  obtain ⟨-, -, -, hreads⟩ := Admissible.writerFirst_concat_iff.mp hw
  rw [acyclic_concat_iff hw]
  unfold Graph.step
  rw [filter_ver_eq hw inv]
  -- the statement for the reads
  suffices key : (σ.reads a.sid (a.txn.extReads.map Prod.snd) = none →
      ¬ Acyclic ((ofTrace l).toAbs.saturation .cc ⊔ Extra l a)) ∧
      ∀ σ₁, σ.reads a.sid (a.txn.extReads.map Prod.snd) = some σ₁ →
        Acyclic ((ofTrace l).toAbs.saturation .cc ⊔ Extra l a) ∧
          Inv (l ++ [a]) (σ₁.writeOpt a.sid (a.txn.lastWrite ())) by
    refine ⟨fun h => key.1 (Option.map_eq_none_iff.mp h), fun σ' h => ?_⟩
    obtain ⟨σ₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
    exact key.2 σ₁ h₁
  have hwriter : ∀ v ∈ a.txn.extReads.map Prod.snd, ((ofTrace l).writer? () v).isSome := by
    intro v hv
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hv
    exact hreads kv hkv
  cases hvals : a.txn.extReads.map Prod.snd with
  | nil =>
    -- no external read
    have hsrc : ∀ p, ¬ Src l a p := by
      intro p hp
      obtain ⟨v, hv, -⟩ := src_iff_mem.mp hp
      rw [hvals] at hv
      exact absurd hv List.not_mem_nil
    have hE : (ofTrace l).toAbs.saturation .cc ⊔ Extra l a = (ofTrace l).toAbs.saturation .cc := by
      funext x y
      exact propext ⟨fun h => h.elim id fun h => absurd h.1 (hsrc y), Or.inl⟩
    refine ⟨fun h => by simp [Graph.reads] at h, fun σ₁ h => ?_⟩
    obtain rfl : σ = σ₁ := by simpa [Graph.reads] using h
    have M : Model ((ofTrace l).writer? ()) ((ofTrace l).toAbs.saturation .cc ⊔ Extra l a)
        (ofTrace l).toAbs.rel (fun s t => t ∈ ofTrace l ∧ t.sid = s) σ := by
      rw [hE]
      exact inv
    have hs' : Acyclic ((ofTrace l).toAbs.saturation .cc ⊔ Extra l a) := by
      rw [hE]
      exact hs
    refine ⟨hs', inv_concat_of_model hw M (fun x => ?_) fun s' x _ => Iff.rfl⟩
    exact ⟨Or.inl, fun h => h.elim id fun h => absurd h (hsrc x)⟩
  | cons t ts =>
    obtain ⟨w, ht⟩ := Option.isSome_iff_exists.mp (hwriter t (by simp [hvals]))
    by_cases hall : ts.all (fun u => decide (u = t)) = true
    · -- one version
      have hsrc : ∀ p, Src l a p ↔ p = w := by
        intro p
        rw [src_iff_mem, hvals]
        constructor
        · rintro ⟨v, hv, hp⟩
          have hvt : v = t := by
            rcases List.mem_cons.mp hv with rfl | hv
            · rfl
            · simpa using List.all_eq_true.mp hall v hv
          subst hvt
          exact Option.some.inj (hp.symm.trans ht)
        · rintro rfl
          exact ⟨t, List.mem_cons_self, ht⟩
      have hTG := transGen_extra_eq_link inv ht hsrc
      rw [acyclic_congr hTG]
      obtain ⟨hr₁, hr₂⟩ := Model.read (s := a.sid) inv hs (value_eq_of_writer?_eq_some _) ht
      have hreads' : σ.reads a.sid (t :: ts) = σ.read a.sid t := by simp [Graph.reads, hall]
      rw [hreads']
      refine ⟨hr₁, fun σ₁ h => ?_⟩
      obtain ⟨hacyc, M⟩ := hr₂ σ₁ h
      refine ⟨hacyc, inv_concat_of_model hw (M.congr hTG.symm) (fun x => ?_) fun s' x hss => ?_⟩
      · exact or_congr Iff.rfl ⟨fun h => (hsrc x).mpr h.2, fun h => ⟨rfl, (hsrc x).mp h⟩⟩
      · exact ⟨fun h => h.resolve_right fun h => hss h.1, Or.inl⟩
    · -- two different versions
      obtain ⟨u, hu, hut⟩ : ∃ u ∈ ts, u ≠ t := by
        by_contra hcon
        exact hall (List.all_eq_true.mpr fun u hu => by
          simpa using fun hne => hcon ⟨u, hu, hne⟩)
      obtain ⟨w', hu'⟩ := Option.isSome_iff_exists.mp (hwriter u (by simp [hvals, hu]))
      have h₁ : Src l a w := src_iff_mem.mpr ⟨t, by simp [hvals], ht⟩
      have h₂ : Src l a w' := src_iff_mem.mpr ⟨u, by simp [hvals, hu], hu'⟩
      have hne : w ≠ w' := fun e => hut (value_eq_of_writer?_eq_some _ u t w (e ▸ hu') ht)
      have hreads' : σ.reads a.sid (t :: ts) = none := by simp [Graph.reads, hall]
      rw [hreads']
      exact ⟨fun _ => not_acyclic_of_two_src h₁ h₂ hne, fun σ₁ h => by cases h⟩

/-! ### The state after a writer-first input -/

theorem inv_nil : Inv ([] : List (Arrival Unit ν)) Graph.empty := by
  have hw : ∀ x, (∅ : History Unit ν).writer? () x = none :=
    fun x => writer?_eq_none_iff.mpr fun t ht => absurd ht (notMem_empty t)
  refine ⟨fun x => ?_, fun x y => ?_, fun s _ t ht => absurd ht.1 (notMem_empty t),
    fun s m h => by cases h⟩
  · simp [Graph.ver, Graph.empty, hw]
  · simp [Graph.below, Graph.empty, hw]

theorem acyclic_nil :
    Acyclic ((ofTrace ([] : List (Arrival Unit ν))).toAbs.saturation .cc) :=
  acyclic_iff.mpr fun a h => by
    obtain ⟨c, hc, -⟩ := TransGen.head'_iff.mp h
    exact notMem_empty a (mem_of_saturation hc).1

/--
The state after a writer-first input. The state is `none` if and only if the history violates
CC. If not, the state describes the saturated relation of CC.
-/
theorem run_spec (hl : Admissible.writerFirst l) :
    ((checker ν).run l = none → ¬ ofTrace l ⊨ .cc) ∧
      ∀ σ, (checker ν).run l = some σ → ofTrace l ⊨ .cc ∧ Inv l σ := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun h => absurd h (Option.some_ne_none Graph.empty), fun σ h => ?_⟩
    obtain rfl : Graph.empty = σ := Option.some.inj h
    exact ⟨(sat_iff_acyclic (le_refl _)).mpr acyclic_nil, inv_nil⟩
  | append_singleton l a ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (hl.of_prefix (List.prefix_append l [a]))
    cases hrun : (checker ν).run l with
    | none =>
      rw [run_concat_of_none hrun]
      exact ⟨fun _ => Pending.not_sat_append (ih₁ hrun) hl.differentiated, fun σ h => by cases h⟩
    | some σ =>
      obtain ⟨hsat, inv⟩ := ih₂ σ hrun
      rw [run_concat_of_some hrun, sat_iff_acyclic (le_refl _)]
      exact step_spec hl ((sat_iff_acyclic (le_refl _)).mp hsat) inv

/-- The checker is correct for CC on writer-first inputs. -/
theorem monitors_writerFirst : (checker ν).Monitors .cc Admissible.writerFirst := by
  intro l hl
  obtain ⟨h₁, h₂⟩ := run_spec hl
  rw [verdictAfter_eq_true_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    exact (h₂ σ hσ).1
  · intro hs
    cases hrun : (checker ν).run l with
    | none => exact absurd hs (h₁ hrun)
    | some σ => exact ⟨σ, rfl⟩

/-! ### Facts about the state after each input -/

theorem reads_cons_of_all {s : ℕ} {t : ν} {ts : List ν}
    (h : ts.all (fun u => decide (u = t)) = true) : σ.reads s (t :: ts) = σ.read s t := by
  simp [Graph.reads, h]

theorem reads_cons_of_not_all {s : ℕ} {t : ν} {ts : List ν}
    (h : ¬ ts.all (fun u => decide (u = t)) = true) : σ.reads s (t :: ts) = none := by
  simp [Graph.reads, h]

theorem ver_read {s : ℕ} {t : ν} {σ₁ : Graph ν} (h : σ.read s t = some σ₁) : σ₁.ver = σ.ver := by
  unfold Graph.read at h
  split at h
  · cases h
    rfl
  · split at h
    · cases h
      rfl
    · split at h
      · cases h
      · cases h
        rfl

theorem ver_reads {s : ℕ} {L : List ν} {σ₁ : Graph ν} (h : σ.reads s L = some σ₁) :
    σ₁.ver = σ.ver := by
  cases L with
  | nil =>
    cases h
    rfl
  | cons t ts =>
    by_cases hall : ts.all (fun u => decide (u = t)) = true
    · rw [reads_cons_of_all hall] at h
      exact ver_read h
    · rw [reads_cons_of_not_all hall] at h
      cases h

theorem ver_writeOpt (s : ℕ) (o : Option ν) (x : ν) :
    (σ.writeOpt s o).ver x = true ↔ o = some x ∨ σ.ver x = true := by
  cases o with
  | none => simp [Graph.writeOpt]
  | some c =>
    simp only [Graph.writeOpt, Graph.ver_write, Bool.or_eq_true, decide_eq_true_eq,
      Option.some.injEq]
    exact or_congr eq_comm Iff.rfl

/-- The versions of a state after a step: the old versions and the last write of the arrival. -/
theorem ver_step {σ' : Graph ν} (h : σ.step a = some σ') (x : ν) :
    σ'.ver x = true ↔ a.txn.lastWrite () = some x ∨ σ.ver x = true := by
  obtain ⟨σ₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [ver_writeOpt, ver_reads h₁]

/-- After a successful run, the versions are the last writes of the arrivals. -/
theorem ver_run (h : (checker ν).run l = some σ) (x : ν) :
    σ.ver x = true ↔ ∃ b ∈ l, b.txn.lastWrite () = some x := by
  induction l using List.reverseRecOn generalizing σ with
  | nil =>
    obtain rfl : Graph.empty = σ := Option.some.inj h
    simp [Graph.ver, Graph.empty]
  | append_singleton l a ih =>
    cases hrun : (checker ν).run l with
    | none =>
      rw [run_concat_of_none hrun] at h
      cases h
    | some τ =>
      rw [run_concat_of_some hrun] at h
      rw [ver_step h, ih hrun]
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
      exact or_comm

theorem cur_read {s s' : ℕ} {t m : ν} {σ₁ : Graph ν} (h : σ.read s t = some σ₁)
    (hm : σ₁.cur s' = some m) : s' = s ∨ σ.cur s' = some m := by
  by_cases hss : s' = s
  · exact Or.inl hss
  · refine Or.inr ?_
    unfold Graph.read at h
    split at h
    · cases h
      simpa [Graph.cur_setCur, Function.update_of_ne hss] using hm
    · split at h
      · cases h
        exact hm
      · split at h
        · cases h
        · cases h
          simpa [Graph.cur_join, Function.update_of_ne hss] using hm

theorem cur_step {s' : ℕ} {m : ν} {σ' : Graph ν} (h : σ.step a = some σ')
    (hm : σ'.cur s' = some m) : s' = a.sid ∨ σ.cur s' = some m := by
  by_cases hss : s' = a.sid
  · exact Or.inl hss
  · refine Or.inr ?_
    obtain ⟨σ₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
    have hm₁ : σ₁.cur s' = some m := by
      cases ho : a.txn.lastWrite () with
      | none => simpa [ho, Graph.writeOpt] using hm
      | some c => simpa [ho, Graph.writeOpt, Graph.cur_write, Function.update_of_ne hss] using hm
    cases hL : (a.txn.extReads.map Prod.snd).filter σ.ver with
    | nil =>
      rw [hL] at h₁
      cases h₁
      exact hm₁
    | cons t ts =>
      rw [hL] at h₁
      by_cases hall : ts.all (fun u => decide (u = t)) = true
      · rw [reads_cons_of_all hall] at h₁
        exact (cur_read h₁ hm₁).resolve_left hss
      · rw [reads_cons_of_not_all hall] at h₁
        cases h₁

/-- After a successful run, each session with a current version has an arrival in the input. -/
theorem cur_run {s : ℕ} {m : ν} (h : (checker ν).run l = some σ) (hm : σ.cur s = some m) :
    ∃ b ∈ l, b.sid = s := by
  induction l using List.reverseRecOn generalizing σ with
  | nil =>
    obtain rfl : Graph.empty = σ := Option.some.inj h
    cases hm
  | append_singleton l a ih =>
    cases hrun : (checker ν).run l with
    | none =>
      rw [run_concat_of_none hrun] at h
      cases h
    | some τ =>
      rw [run_concat_of_some hrun] at h
      rcases cur_step h hm with rfl | hm'
      · exact ⟨a, by simp, rfl⟩
      · obtain ⟨b, hb, hbs⟩ := ih hrun hm'
        exact ⟨b, List.mem_append_left _ hb, hbs⟩

/-! ### Inputs without a late writer -/

/-- A step does not use the external reads of values that are not versions. -/
theorem step_eraseReads {keep : Unit → ν → Bool} (hk : ∀ v, σ.ver v = true → keep () v = true)
    (a : Arrival Unit ν) : σ.step ⟨a.sid, a.txn.eraseReads keep⟩ = σ.step a := by
  have e : ((a.txn.eraseReads keep).extReads.map Prod.snd).filter σ.ver =
      (a.txn.extReads.map Prod.snd).filter σ.ver := by
    rw [Txn.extReads_eraseReads, List.filter_map, List.filter_map, List.filter_filter]
    congr 1
    refine List.filter_congr fun kv _ => ?_
    by_cases hv : σ.ver kv.2 = true
    · simp [hv, hk kv.2 hv]
    · simp [hv]
  simp only [Graph.step, e, Txn.lastWrite_eraseReads]

/-- The removal of external reads does not change the state, if `keep` accepts each last write
of the input. -/
theorem run_eraseReads {keep : Unit → ν → Bool}
    (hk : ∀ b ∈ l, ∀ v, b.txn.lastWrite () = some v → keep () v = true) :
    (checker ν).run (eraseReads keep l) = (checker ν).run l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    have ih' := ih fun b hb => hk b (List.mem_append_left _ hb)
    rw [eraseReads_append]
    change (checker ν).run (eraseReads keep l ++ [⟨a.sid, a.txn.eraseReads keep⟩]) = _
    cases hrun : (checker ν).run l with
    | none =>
      rw [run_concat_of_none hrun, run_concat_of_none (ih'.trans hrun)]
    | some σ =>
      rw [run_concat_of_some hrun, run_concat_of_some (ih'.trans hrun)]
      refine step_eraseReads (fun v hv => ?_) a
      obtain ⟨b, hb, hbv⟩ := (ver_run hrun v).mp hv
      exact hk b (List.mem_append_left _ hb) v hbv

/-- The removal of the external reads without a writer does not change the state. -/
theorem run_eraseUnresolved (l : List (Arrival Unit ν)) :
    (checker ν).run (eraseUnresolved l) = (checker ν).run l :=
  run_eraseReads fun b hb _ hbv => writer?_ofTrace_isSome_iff.mpr ⟨b, hb, hbv⟩

/--
**The checker is correct for CC with one key.** Assume decidable equality on values.
After each input without a late writer, the verdict is `true` exactly when the history satisfies
CC. An external read can have no matching last write in the input.
-/
theorem monitors : (checker ν).Monitors .cc Admissible.noLateWriter := by
  intro l hl
  have h := monitors_writerFirst (eraseUnresolved l) hl.writerFirst_eraseUnresolved
  rw [sat_ofTrace_eraseUnresolved] at h
  rw [← h, OnlineChecker.verdictAfter, OnlineChecker.verdictAfter, run_eraseUnresolved]

/-- The properties of each state that the checker reaches without a violation. -/
structure Graph.WF (σ : Graph ν) : Prop where
  /-- The order relates only versions. -/
  ver_of_below : ∀ x y, σ.below x y = true → σ.ver x = true ∧ σ.ver y = true
  /-- The order is irreflexive. -/
  below_irrefl : ∀ x, σ.below x x = false
  /-- The current version of a session is a version. -/
  ver_of_cur : ∀ s m, σ.cur s = some m → σ.ver m = true

/-- A successful run on an input without a late writer gives a graph that satisfies `Graph.WF`. -/
theorem wf_run (hl : Admissible.noLateWriter l) (h : (checker ν).run l = some σ) : σ.WF := by
  rw [← run_eraseUnresolved] at h
  obtain ⟨hsat, inv⟩ := (run_spec hl.writerFirst_eraseUnresolved).2 σ h
  have hacyc := (sat_iff_acyclic (le_refl _)).mp hsat
  refine ⟨fun x y hxy => ?_, fun x => ?_, fun s m hm => ?_⟩
  · obtain ⟨t, u, ht, hu, -⟩ := (inv.below x y).mp hxy
    exact ⟨(inv.ver x).mpr (by simp [ht]), (inv.ver y).mpr (by simp [hu])⟩
  · rw [Bool.eq_false_iff]
    intro hxx
    obtain ⟨t, u, ht, hu, htu⟩ := (inv.below x x).mp hxx
    obtain rfl : t = u := Option.some.inj (ht.symm.trans hu)
    exact acyclic_iff.mp hacyc t htu
  · obtain ⟨w, hw, -⟩ := inv.curSome s m hm
    exact (inv.ver m).mpr (by simp [hw])

end IsolationMonitoring.Optimal.CC.OneKey
