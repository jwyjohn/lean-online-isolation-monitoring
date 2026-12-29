module

public import IsolationMonitoring.Monitoring.Arrival

/-!
# Edges from an arrival with earlier writers

Let `T` be a new transaction after the history `H`, and let the new history be differentiated. Let
each external read of `H` and each external read of `T` have a writer in `H`. Then `T` has no
outgoing edge in `so ∪ wr`. For RC, RA, and CC, each new inferred edge comes from an external read
of `T`. This file proves these statements.

## Main definitions

* `Staleness.GoodArrival H s T`: the conditions above for the transaction `T` in session `s`.
* `Staleness.newReads H T`: the external reads of `T` with their writers in `H`.
* `Staleness.Parent H s rs p`: `p` is an earlier transaction of session `s` or a writer in `rs`.
* `Staleness.NewPremise I H s rs t₂ j`: for RC, RA, and CC, `t₂` satisfies the premise of level `I`
  for the external read with index `j` of the new transaction.
* `Staleness.NewEdge I H s rs`: for RC, RA, and CC, the edges that the new transaction gives to the
  saturated relation.

## Main statements

`Staleness.goodArrival_of_writerFirst` gives `GoodArrival` for the last arrival of a
writer-first input. The following statements use `GoodArrival H s T`.

* `Staleness.rel_push`: `so ∪ wr` after the arrival.
* `Staleness.transGen_rel_push`: the ancestors after the arrival.
* `Staleness.acyclic_rel_push`: if `so ∪ wr` is acyclic before the arrival, it is acyclic after the
  arrival.
* `Staleness.inferred_push`: the inferred edges after the arrival, for RC, RA, and CC.
* `Staleness.saturation_push`: the saturated relation after the arrival, for RC, RA, and CC.
-/

@[expose] public section

namespace IsolationMonitoring

namespace Staleness

open History Relation

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {H : History κ ν} {s : ℕ} {T : Txn κ ν}
  {a b u w : TxnId} {k : κ} {I : Level}

/-! ### The history after one arrival -/

/--
The transaction `T` arrives in session `s` after the history `H`. Three conditions hold. Each
external read of `H` has a writer in `H`. Each external read of `T` has a writer in `H`. The history
after the arrival is differentiated. Thus `T` is not the writer of an external read.
-/
structure GoodArrival (H : History κ ν) (s : ℕ) (T : Txn κ ν) : Prop where
  /-- The history after the arrival is differentiated. -/
  diff : (H.push s T).Differentiated
  /-- Each external read of `H` has a writer in `H`. -/
  resolved : H.ReadsResolved
  /-- Each external read of `T` has a writer in `H`. -/
  reads : ∀ kv ∈ T.extReads, (H.writer? kv.1 kv.2).isSome

/-- The last arrival of a writer-first input satisfies the conditions of `GoodArrival`. -/
theorem goodArrival_of_writerFirst {l : List (Arrival κ ν)} {a : Arrival κ ν}
    (hw : Admissible.writerFirst (l ++ [a])) : GoodArrival (ofTrace l) a.sid a.txn := by
  obtain ⟨hw₀, hd, -, hreads⟩ := Admissible.writerFirst_concat_iff.mp hw
  rw [ofTrace_concat] at hd
  exact ⟨hd, hw₀.readsResolved, hreads⟩

/-- The keys of the external reads of `T` with their writers in `H`. The list does not contain a
read without a writer in `H`. -/
def newReads (H : History κ ν) (T : Txn κ ν) : List (κ × TxnId) := T.extReads.filterMap H.resolve

/--
A parent of the new transaction of session `s`: a transaction of session `s` in `H`, or a writer in
`rs`. The list `rs` contains the external reads of the new transaction with their writers. Each
earlier transaction of the session is a parent, not only the last one. The theorem `rel_push` shows
the relation to `so ∪ wr`.
-/
def Parent (H : History κ ν) (s : ℕ) (rs : List (κ × TxnId)) (p : TxnId) : Prop :=
  (p ∈ H ∧ p.sid = s) ∨ p ∈ rs.map Prod.snd

/-- The transaction `t₂` satisfies the premise of level `I` for the external read with index `j` of
the new transaction. The definition is for RC, RA, and CC. Each other level has the case of CC. -/
def NewPremise (I : Level) (H : History κ ν) (s : ℕ) (rs : List (κ × TxnId)) (t₂ : TxnId)
    (j : ℕ) : Prop :=
  match I with
  | .rc => ∃ i < j, (rs[i]?).map Prod.snd = some t₂
  | .ra => Parent H s rs t₂
  | _ => ∃ p, Parent H s rs p ∧ ReflTransGen H.toAbs.rel t₂ p

/--
The edges that the new transaction gives to the saturated relation, for RC, RA, and CC. The first
part contains an edge from each parent to the new transaction. The second part contains the inferred
edges for its external reads. The old relation can already contain such an edge. The theorem
`saturation_push` gives the conditions.
-/
def NewEdge (I : Level) (H : History κ ν) (s : ℕ) (rs : List (κ × TxnId)) (a b : TxnId) : Prop :=
  (Parent H s rs a ∧ b = H.nextId s) ∨
    ∃ j k, rs[j]? = some (k, b) ∧ a ≠ b ∧ H.toAbs.Writes a k ∧ NewPremise I H s rs a j

/-- Each writer in `newReads H T` is in the old history `H`. -/
theorem writer_mem_of_mem_newReads (h : w ∈ (newReads H T).map Prod.snd) : w ∈ H := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  obtain ⟨kv, -, hkv⟩ := List.mem_filterMap.mp hx
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hkv
  exact mem_of_writer? hw

theorem Parent.mem (h : Parent H s (newReads H T) a) : a ∈ H :=
  h.elim And.left writer_mem_of_mem_newReads

theorem filterMap_resolve_push (hd : (H.push s T).Differentiated) {L : List (κ × ν)}
    (hL : ∀ kv ∈ L, (H.writer? kv.1 kv.2).isSome) :
    L.filterMap (H.push s T).resolve = L.filterMap H.resolve := by
  refine List.filterMap_congr rfl fun kv hkv => ?_
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hL kv hkv)
  simp [resolve, hw, writer?_of_le (le_push H s T) hd hw]

theorem reads_push_new (h : GoodArrival H s T) :
    (H.push s T).toAbs.reads (H.nextId s) = newReads H T := by
  rw [toAbs_reads, txn_push_nextId, filterMap_resolve_push h.diff h.reads, newReads]

theorem reads_push_of_ne (h : GoodArrival H s T) (hu : u ≠ H.nextId s) :
    (H.push s T).toAbs.reads u = H.toAbs.reads u := by
  by_cases hm : u ∈ H
  · exact Incremental.push_reads_of_mem h.diff h.resolved hm
  · rw [toAbs_reads_of_notMem hm, toAbs_reads_of_notMem]
    exact fun h' => (mem_push.mp h').elim hm hu

theorem writes_push_of_ne (hu : u ≠ H.nextId s) :
    (H.push s T).toAbs.Writes u k ↔ H.toAbs.Writes u k := by
  rw [toAbs_writes_iff, toAbs_writes_iff, txn_push_of_ne hu]

theorem writes_push_new : (H.push s T).toAbs.Writes (H.nextId s) k ↔ k ∈ T.writeKeys := by
  rw [toAbs_writes_iff, txn_push_nextId]

/-! ### The relations after one arrival -/

/-- Let the arrival satisfy `GoodArrival`. Then the relation `so ∪ wr` after the arrival is the old
relation with an edge from each parent to the new transaction. -/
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

/-- If the arrival satisfies `GoodArrival`, the new transaction has no outgoing edge in
`so ∪ wr`. -/
theorem not_rel_push_nextId (h : GoodArrival H s T) :
    ¬ (H.push s T).toAbs.rel (H.nextId s) b := by
  intro hr
  rcases (rel_push h).mp hr with hr | ⟨hr, -⟩
  · exact nextId_notMem H s (mem_of_rel hr).1
  · exact nextId_notMem H s hr.mem

/-- The ancestors after an arrival that satisfies `GoodArrival`. The old ancestors stay. The new
transaction gets its parents and their ancestors as ancestors. -/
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

/-- Let the arrival satisfy `GoodArrival`, and let `b` be different from the new transaction. Then
the ancestors of `b` do not change. -/
theorem reflTransGen_rel_push_of_ne (h : GoodArrival H s T) (hb : b ≠ H.nextId s) :
    ReflTransGen (H.push s T).toAbs.rel a b ↔ ReflTransGen H.toAbs.rel a b := by
  rw [reflTransGen_iff_eq_or_transGen, reflTransGen_iff_eq_or_transGen, transGen_rel_push h]
  simp [hb]

/-- Let the arrival satisfy `GoodArrival`. If the relation `so ∪ wr` is acyclic before the arrival,
it is acyclic after the arrival. -/
theorem acyclic_rel_push (h : GoodArrival H s T) (ha : Acyclic H.toAbs.rel) :
    Acyclic (H.push s T).toAbs.rel := by
  refine acyclic_iff.mpr fun a haa => ?_
  rcases (transGen_rel_push h).mp haa with haa | ⟨⟨p, hp, hap⟩, rfl⟩
  · exact ha.irrefl a haa
  · exact nextId_notMem H s (reflTransGen_rel_mem hap hp.mem)

/-- The inferred edges after an arrival that satisfies `GoodArrival`, for RC, RA, and CC. Each new
edge comes from an external read of the new transaction. -/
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
      exact nextId_notMem H s (mem_of_rel hc).2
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
      exact writer_mem_of_mem_newReads (List.mem_map_of_mem (List.mem_of_getElem? hx))
    | ra => exact Parent.mem hp
    | cc =>
      obtain ⟨p, hp, hap⟩ := hp
      exact reflTransGen_rel_mem hap hp.mem
    | _ => exact absurd hI (by decide)
  have hmem' : ∀ t₃ j, I.premise H.toAbs (fun _ _ => False) a t₃ j → a ∈ H := by
    intro t₃ j hp
    cases I with
    | rc => exact (mem_of_rel (Premise.rc_ra (co := fun _ _ => False) hp)).1
    | ra => exact (mem_of_rel hp).1
    | cc =>
      obtain ⟨c, hc, -⟩ := TransGen.head'_iff.mp hp
      exact (mem_of_rel hc).1
    | _ => exact absurd hI (by decide)
  constructor
  · rintro ⟨t₃, j, k, hr, hne, hw, hp⟩
    by_cases ht₃ : t₃ = H.nextId s
    · subst ht₃
      rw [reads_push_new h] at hr
      rw [hnew] at hp
      exact Or.inr ⟨j, k, hr, hne, (writes_push_of_ne (ne_nextId_of_mem (hmem j hp))).mp hw, hp⟩
    · rw [reads_push_of_ne h ht₃] at hr
      rw [hold t₃ j ht₃] at hp
      exact Or.inl ⟨t₃, j, k, hr, hne,
        (writes_push_of_ne (ne_nextId_of_mem (hmem' t₃ j hp))).mp hw, hp⟩
  · rintro (⟨t₃, j, k, hr, hne, hw, hp⟩ | ⟨j, k, hr, hne, hw, hp⟩)
    · have ht₃ : t₃ ≠ H.nextId s := ne_nextId_of_mem (mem_of_mem_reads (List.mem_of_getElem? hr))
      exact ⟨t₃, j, k, by rw [reads_push_of_ne h ht₃]; exact hr, hne,
        (writes_push_of_ne (ne_nextId_of_mem (hmem' t₃ j hp))).mpr hw, (hold t₃ j ht₃).mpr hp⟩
    · exact ⟨H.nextId s, j, k, by rw [reads_push_new h]; exact hr, hne,
        (writes_push_of_ne (ne_nextId_of_mem (hmem j hp))).mpr hw, (hnew j).mpr hp⟩

/-- **Locality.** Let the level be RC, RA, or CC, and let the arrival satisfy `GoodArrival`. Then
the saturated relation after the arrival is the old relation with the edges `NewEdge`. -/
theorem saturation_push (hI : I ≤ .cc) (h : GoodArrival H s T) :
    (H.push s T).toAbs.saturation I =
      H.toAbs.saturation I ⊔ NewEdge I H s (newReads H T) := by
  funext a b
  refine propext ?_
  simp only [AbsHistory.saturation, rel_sup_apply, rel_push h, inferred_push hI h, NewEdge]
  tauto

end Staleness

end IsolationMonitoring
