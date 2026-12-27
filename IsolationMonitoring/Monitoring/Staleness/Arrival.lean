module

public import IsolationMonitoring.Monitoring.Staleness.Basic
public import IsolationMonitoring.Isolation.Saturation
public import IsolationMonitoring.Isolation.Finite

/-!
# The saturated relation after one arrival

Let each read of the new transaction have a writer in the history before the arrival. Then the new
transaction has no outgoing edge in `so ∪ wr`, and each new inferred edge comes from a read of the
new transaction. This file proves these statements for one arrival.

## Main definitions

* `Staleness.GoodArrival H s T`: the transaction `T` arrives in session `s` after the history `H`,
  each read has a writer in `H`, and the new history is differentiated.
* `Staleness.newReads H T`: the external reads of `T` with their writers in `H`.
* `Staleness.Parent H s rs p`: `p` is a direct predecessor of the new transaction in `so ∪ wr`.
* `Staleness.NewPremise I H s rs t₂ j`: the premise of level `I` for the read with index `j` of the
  new transaction.
* `Staleness.NewEdge I H s rs`: the new edges of the saturated relation.

## Main statements

* `Staleness.rel_push`: `so ∪ wr` after the arrival.
* `Staleness.transGen_rel_push`: the ancestors after the arrival.
* `Staleness.saturation_push`: the saturated relation after the arrival, for RC, RA, and CC.
-/

@[expose] public section

namespace IsolationMonitoring.Staleness

open History Relation

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {H : History κ ν} {s : ℕ} {T : Txn κ ν}
  {a b u w : TxnId} {k : κ} {v : ν} {I : Level}

/--
The transaction `T` arrives in session `s` after the history `H`. Each read has a writer in the
history before the arrival, and the new history is differentiated.
-/
structure GoodArrival (H : History κ ν) (s : ℕ) (T : Txn κ ν) : Prop where
  /-- The history after the arrival is differentiated. -/
  diff : (H.push s T).Differentiated
  /-- Each external read of `H` has a writer in `H`. -/
  resolved : H.ReadsResolved
  /-- Each external read of `T` has a writer in `H`. -/
  reads : ∀ kv ∈ T.extReads, (H.writer? kv.1 kv.2).isSome

/-- The external reads of `T` with their writers in `H`. -/
def newReads (H : History κ ν) (T : Txn κ ν) : List (κ × TxnId) := T.extReads.filterMap H.resolve

/-- `p` is a direct predecessor of the new transaction of session `s` with the reads `rs`. -/
def Parent (H : History κ ν) (s : ℕ) (rs : List (κ × TxnId)) (p : TxnId) : Prop :=
  (p ∈ H ∧ p.sid = s) ∨ p ∈ rs.map Prod.snd

/-- The premise of level `I ≤ cc` for the read with index `j` of the new transaction. -/
def NewPremise (I : Level) (H : History κ ν) (s : ℕ) (rs : List (κ × TxnId)) (t₂ : TxnId)
    (j : ℕ) : Prop :=
  match I with
  | .rc => ∃ i < j, (rs[i]?).map Prod.snd = some t₂
  | .ra => Parent H s rs t₂
  | _ => ∃ p, Parent H s rs p ∧ ReflTransGen H.toAbs.rel t₂ p

/-- The edges that the new transaction adds to the saturated relation. -/
def NewEdge (I : Level) (H : History κ ν) (s : ℕ) (rs : List (κ × TxnId)) (a b : TxnId) : Prop :=
  (Parent H s rs a ∧ b = H.nextId s) ∨
    ∃ j k, rs[j]? = some (k, b) ∧ a ≠ b ∧ H.toAbs.Writes a k ∧ NewPremise I H s rs a j

/-! ### The parts of the history -/

omit [DecidableEq κ] [DecidableEq ν] in
theorem ne_nextId (h : a ∈ H) : a ≠ H.nextId s := fun e => nextId_notMem H s (e ▸ h)

theorem rel_mem_left (h : H.toAbs.rel a b) : a ∈ H := mem_ids.mp ((toAbs_support H).rel_left h)

theorem rel_mem_right (h : H.toAbs.rel a b) : b ∈ H := mem_ids.mp ((toAbs_support H).rel_right h)

theorem reflTransGen_rel_mem (h : ReflTransGen H.toAbs.rel a b) (hb : b ∈ H) : a ∈ H := by
  rcases ReflTransGen.cases_head h with rfl | ⟨c, hac, -⟩
  · exact hb
  · exact rel_mem_left hac

theorem mem_newReads_mem (h : w ∈ (newReads H T).map Prod.snd) : w ∈ H := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  obtain ⟨kv, -, hkv⟩ := List.mem_filterMap.mp hx
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hkv
  exact mem_of_writer? hw

theorem Parent.mem (h : Parent H s (newReads H T) a) : a ∈ H := h.elim And.left mem_newReads_mem

theorem writer?_push (hd : (H.push s T).Differentiated) (h : H.writer? k v = some w) :
    (H.push s T).writer? k v = some w := by
  refine (writer?_eq_some_iff hd).mpr ⟨mem_of_le (le_push H s T) (mem_of_writer? h), ?_⟩
  rw [txn_push_of_mem s T (mem_of_writer? h)]
  exact lastWrite_of_writer? h

theorem filterMap_resolve_push (hd : (H.push s T).Differentiated) {L : List (κ × ν)}
    (hL : ∀ kv ∈ L, (H.writer? kv.1 kv.2).isSome) :
    L.filterMap (H.push s T).resolve = L.filterMap H.resolve := by
  refine List.filterMap_congr rfl fun kv hkv => ?_
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hL kv hkv)
  simp [resolve, hw, writer?_push hd hw]

theorem reads_push_new (h : GoodArrival H s T) :
    (H.push s T).toAbs.reads (H.nextId s) = newReads H T := by
  rw [toAbs_reads, txn_push_nextId, filterMap_resolve_push h.diff h.reads, newReads]

theorem reads_push_of_ne (h : GoodArrival H s T) (hu : u ≠ H.nextId s) :
    (H.push s T).toAbs.reads u = H.toAbs.reads u := by
  by_cases hm : u ∈ H
  · rw [toAbs_reads, toAbs_reads, txn_push_of_mem s T hm,
      filterMap_resolve_push h.diff (h.resolved u (mem_ids.mpr hm))]
  · rw [toAbs_reads_of_notMem hm, toAbs_reads_of_notMem]
    exact fun h' => (mem_push.mp h').elim hm hu

theorem writes_push_of_ne (hu : u ≠ H.nextId s) :
    (H.push s T).toAbs.Writes u k ↔ H.toAbs.Writes u k := by
  rw [toAbs_writes_iff, toAbs_writes_iff]
  by_cases hm : u ∈ H
  · rw [txn_push_of_mem s T hm]
  · rw [txn_of_notMem hm, txn_of_notMem fun h' => (mem_push.mp h').elim hm hu]

theorem writes_push_new : (H.push s T).toAbs.Writes (H.nextId s) k ↔ k ∈ T.writeKeys := by
  rw [toAbs_writes_iff, txn_push_nextId]

omit [DecidableEq κ] [DecidableEq ν] in
theorem so_push : (H.push s T).so a b ↔ H.so a b ∨ (a ∈ H ∧ a.sid = s) ∧ b = H.nextId s := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    rcases mem_push.mp h₃ with h₃ | rfl
    · exact Or.inl ⟨h₁, h₂, h₃⟩
    · refine Or.inr ⟨⟨?_, h₁⟩, rfl⟩
      have h₁ : a.sid = s := h₁
      rw [mem_def, h₁]
      exact h₂
  · rintro (h | ⟨⟨h₁, h₂⟩, rfl⟩)
    · exact so_of_le (le_push H s T) h
    · refine ⟨h₂, ?_, mem_push.mpr (Or.inr rfl)⟩
      rw [mem_def, h₂] at h₁
      exact h₁

/-! ### The relation after the arrival -/

/-- The relation `so ∪ wr` after the arrival: the new transaction gets an edge from each parent. -/
theorem rel_push (h : GoodArrival H s T) : (H.push s T).toAbs.rel a b ↔
    H.toAbs.rel a b ∨ Parent H s (newReads H T) a ∧ b = H.nextId s := by
  have hwr : (H.push s T).toAbs.wr a b ↔
      H.toAbs.wr a b ∨ a ∈ (newReads H T).map Prod.snd ∧ b = H.nextId s := by
    by_cases hb : b = H.nextId s
    · subst hb
      simp [AbsHistory.wr, reads_push_new h, toAbs_reads_of_notMem (nextId_notMem H s)]
    · simp [AbsHistory.wr, reads_push_of_ne h hb, hb]
  rw [AbsHistory.rel_iff, AbsHistory.rel_iff, hwr, toAbs_so, toAbs_so, so_push, Parent]
  tauto

theorem not_rel_push_nextId (h : GoodArrival H s T) :
    ¬ (H.push s T).toAbs.rel (H.nextId s) b := by
  intro hr
  rcases (rel_push h).mp hr with hr | ⟨hr, -⟩
  · exact nextId_notMem H s (rel_mem_left hr)
  · exact nextId_notMem H s hr.mem

/-- The ancestors after the arrival. The new transaction is not an ancestor of a transaction. -/
theorem transGen_rel_push (h : GoodArrival H s T) :
    TransGen (H.push s T).toAbs.rel a b ↔ TransGen H.toAbs.rel a b ∨
      (∃ p, Parent H s (newReads H T) p ∧ ReflTransGen H.toAbs.rel a p) ∧ b = H.nextId s := by
  constructor
  · intro hab
    induction hab with
    | single hab =>
      rcases (rel_push h).mp hab with hab | ⟨hp, rfl⟩
      · exact Or.inl (TransGen.single hab)
      · exact Or.inr ⟨⟨_, hp, ReflTransGen.refl⟩, rfl⟩
    | tail _ hcb ih =>
      rcases ih with ih | ⟨-, rfl⟩
      · rcases (rel_push h).mp hcb with hcb | ⟨hp, rfl⟩
        · exact Or.inl (ih.tail hcb)
        · exact Or.inr ⟨⟨_, hp, ih.to_reflTransGen⟩, rfl⟩
      · exact absurd hcb (not_rel_push_nextId h)
  · have hmono : H.toAbs.rel ≤ (H.push s T).toAbs.rel := fun _ _ hr => (rel_push h).mpr (Or.inl hr)
    rintro (hab | ⟨⟨p, hp, hap⟩, rfl⟩)
    · exact TransGen.mono hmono _ _ hab
    · exact TransGen.tail' (ReflTransGen.mono hmono _ _ hap) ((rel_push h).mpr (Or.inr ⟨hp, rfl⟩))

/-- The ancestors of an old transaction do not change. -/
theorem reflTransGen_rel_push_of_ne (h : GoodArrival H s T) (hb : b ≠ H.nextId s) :
    ReflTransGen (H.push s T).toAbs.rel a b ↔ ReflTransGen H.toAbs.rel a b := by
  rw [reflTransGen_iff_eq_or_transGen, reflTransGen_iff_eq_or_transGen, transGen_rel_push h]
  simp [hb]

/-- The relation `so ∪ wr` stays acyclic. -/
theorem acyclic_rel_push (h : GoodArrival H s T) (ha : Acyclic H.toAbs.rel) :
    Acyclic (H.push s T).toAbs.rel := by
  refine acyclic_iff.mpr fun a haa => ?_
  rcases (transGen_rel_push h).mp haa with haa | ⟨⟨p, hp, hap⟩, rfl⟩
  · exact ha.irrefl a haa
  · exact nextId_notMem H s (reflTransGen_rel_mem hap hp.mem)

/-- The inferred edges after the arrival: each new edge comes from a read of the new transaction. -/
theorem inferred_push (hI : I ≤ .cc) (h : GoodArrival H s T) :
    (H.push s T).toAbs.inferred I.premise a b ↔ H.toAbs.inferred I.premise a b ∨
      ∃ j k, (newReads H T)[j]? = some (k, b) ∧ a ≠ b ∧ H.toAbs.Writes a k ∧
        NewPremise I H s (newReads H T) a j := by
  -- the premise for an old reader
  have hold : ∀ t₃ j, t₃ ≠ H.nextId s →
      (I.premise (H.push s T).toAbs (fun _ _ => False) a t₃ j ↔
        I.premise H.toAbs (fun _ _ => False) a t₃ j) := by
    intro t₃ j ht₃
    cases I with
    | rc =>
      change (∃ i < j, _) ↔ ∃ i < j, _
      rw [reads_push_of_ne h ht₃]
    | ra => exact (rel_push h).trans (or_iff_left fun hp => ht₃ hp.2)
    | cc => exact (transGen_rel_push h).trans (or_iff_left fun hp => ht₃ hp.2)
    | _ => exact absurd hI (by decide)
  -- the premise for the new reader
  have hnew : ∀ j, I.premise (H.push s T).toAbs (fun _ _ => False) a (H.nextId s) j ↔
      NewPremise I H s (newReads H T) a j := by
    intro j
    have hn : ∀ x, ¬ TransGen H.toAbs.rel x (H.nextId s) := fun x hx => by
      obtain ⟨c, -, hc⟩ := TransGen.tail'_iff.mp hx
      exact nextId_notMem H s (rel_mem_right hc)
    cases I with
    | rc =>
      change (∃ i < j, _) ↔ ∃ i < j, _
      rw [reads_push_new h]
    | ra =>
      refine (rel_push h).trans ?_
      have : ¬ H.toAbs.rel a (H.nextId s) := fun hr => hn _ (TransGen.single hr)
      simp [this, NewPremise]
    | cc => exact (transGen_rel_push h).trans (by simp [hn, NewPremise])
    | _ => exact absurd hI (by decide)
  -- the source of an edge is an old transaction
  have hmem : ∀ j, NewPremise I H s (newReads H T) a j → a ∈ H := by
    intro j hp
    cases I with
    | rc =>
      obtain ⟨i, -, hi⟩ := hp
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact mem_newReads_mem (List.mem_map_of_mem (List.mem_of_getElem? hx))
    | ra => exact Parent.mem hp
    | cc =>
      obtain ⟨p, hp, hap⟩ := hp
      exact reflTransGen_rel_mem hap hp.mem
    | _ => exact absurd hI (by decide)
  have hmem' : ∀ t₃ j, I.premise H.toAbs (fun _ _ => False) a t₃ j → a ∈ H := by
    intro t₃ j hp
    cases I with
    | rc => exact rel_mem_left (Premise.rc_ra (co := fun _ _ => False) hp)
    | ra => exact rel_mem_left hp
    | cc =>
      obtain ⟨c, hc, -⟩ := TransGen.head'_iff.mp hp
      exact rel_mem_left hc
    | _ => exact absurd hI (by decide)
  constructor
  · rintro ⟨t₃, j, k, hr, hne, hw, hp⟩
    by_cases ht₃ : t₃ = H.nextId s
    · subst ht₃
      rw [reads_push_new h] at hr
      rw [hnew] at hp
      exact Or.inr ⟨j, k, hr, hne, (writes_push_of_ne (ne_nextId (hmem j hp))).mp hw, hp⟩
    · rw [reads_push_of_ne h ht₃] at hr
      rw [hold t₃ j ht₃] at hp
      exact Or.inl ⟨t₃, j, k, hr, hne, (writes_push_of_ne (ne_nextId (hmem' t₃ j hp))).mp hw, hp⟩
  · rintro (⟨t₃, j, k, hr, hne, hw, hp⟩ | ⟨j, k, hr, hne, hw, hp⟩)
    · have ht₃ : t₃ ≠ H.nextId s := ne_nextId (mem_of_mem_reads (List.mem_of_getElem? hr))
      exact ⟨t₃, j, k, by rw [reads_push_of_ne h ht₃]; exact hr, hne,
        (writes_push_of_ne (ne_nextId (hmem' t₃ j hp))).mpr hw, (hold t₃ j ht₃).mpr hp⟩
    · exact ⟨H.nextId s, j, k, by rw [reads_push_new h]; exact hr, hne,
        (writes_push_of_ne (ne_nextId (hmem j hp))).mpr hw, (hnew j).mpr hp⟩

/-- **Locality.** The saturated relation after the arrival is the old relation and the edges
`NewEdge`. -/
theorem saturation_push (hI : I ≤ .cc) (h : GoodArrival H s T) :
    (H.push s T).toAbs.saturation I =
      H.toAbs.saturation I ⊔ NewEdge I H s (newReads H T) := by
  funext a b
  refine propext ?_
  simp only [AbsHistory.saturation, rel_sup_apply, rel_push h, inferred_push hI h, NewEdge]
  tauto

end IsolationMonitoring.Staleness
