module

public import IsolationMonitoring.Isolation.Finite
public import IsolationMonitoring.Monitoring.Incremental.Growth
public import IsolationMonitoring.Monitoring.Trace

/-!
# Locality of the saturation relation

Let a new transaction `t` arrive, and let the input satisfy `Admissible.prefixResolved`. Then each
new edge of the saturation relation of a weak level is one of these edges:

* a session edge into `t`;
* a write-read edge into `t`;
* an inferred edge that `t` gives as the reader.

The premise of a weak axiom uses only the reader and its predecessors by session order and
write-read. The new transaction is not a predecessor of an old transaction. Thus an old reader
gives no new edge.

The proof uses two parts of the predicate `prefixResolved`: the history is differentiated, and each
external read has a writer after each arrival. The second part alone is not sufficient. If the
history is not differentiated, a new writer can become the writer of an old read.

Under the same conditions, an edge of this relation can leave `t` only if `t` is the writer of one
of its own external reads. The writer of a value is the transaction whose last write of the key has
this value. In a writer-first input (`Admissible.writerFirst`) this case does not occur. Then no
edge leaves `t`.

## Main definitions

* `Incremental.newId l a`: the identifier of the transaction of the arrival `a` after the
  arrivals `l`.

## Main statements

* `Incremental.push_reads_of_mem`, `Incremental.push_rel_of_ne`,
  `Incremental.push_transGen_of_ne`: a new transaction does not change the reads and the
  predecessors of an old transaction.
* `Incremental.saturation_concat_iff`: **locality.** The edges after the arrival are the old edges
  and the edges of the three kinds above.
* `Incremental.saturation_concat_cases`: the same statement as a list of cases for one edge.
* `Incremental.inferred_concat_iff`: the inferred edges after the arrival are the union of the old
  inferred edges and the edges that `t` gives. The transaction `t` can also give an old edge.
* `Incremental.wr_self_of_saturation_new`: if an edge leaves `t`, then `t` is the writer of one of
  its own external reads.
* `Incremental.not_saturation_new`: in a writer-first input, no edge leaves `t`.
* `Incremental.not_saturation_new_of_not_wr_self`, `Incremental.not_saturation_new_of_sat`: no
  edge leaves `t` if `t` does not read from itself, or if the new history satisfies the level.

The names with `_of_writerFirst` give the same statements for writer-first inputs. The file
`Monitoring/Incremental/Examples.lean` contains examples that need the conditions.
-/

@[expose] public section

namespace IsolationMonitoring.Incremental

open History Relation

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {I : Level}

/-! ### General lemmas -/

section General

variable {H : History κ ν} {s : ℕ} {T : Txn κ ν} {a b t₁ t₂ : TxnId}

omit [DecidableEq κ] [DecidableEq ν] in
/-- An old transaction is not the new transaction. -/
theorem ne_nextId_of_mem (h : a ∈ H) : a ≠ H.nextId s :=
  fun e => nextId_notMem H s (e ▸ h)

omit [DecidableEq κ] [DecidableEq ν] in
/-- A session edge to an old transaction is an old edge. -/
theorem push_so_of_ne (hb : b ≠ H.nextId s) (h : (H.push s T).so a b) : H.so a b :=
  ⟨h.1, h.2.1, (mem_push.mp h.2.2).resolve_right hb⟩

omit [DecidableEq κ] [DecidableEq ν] in
/-- No session edge leaves the new transaction. -/
theorem not_push_so_nextId : ¬ (H.push s T).so (H.nextId s) b := by
  intro h
  rcases mem_push.mp h.2.2 with hb | rfl
  · exact nextId_notMem H s (so.mem_left (H := H) ⟨h.1, h.2.1, hb⟩)
  · exact so_irrefl _ h

/-- In a history in which each external read has a writer, the abstract reads of a transaction
have the same number as its external reads. -/
theorem length_reads (hr : H.ReadsResolved) (t : TxnId) :
    (H.toAbs.reads t).length = (H.txn t).extReads.length := by
  by_cases ht : t ∈ H
  · rw [toAbs_reads, List.length_filterMap_eq_countP, List.countP_eq_length]
    intro kv hkv
    simpa [resolve] using hr t (mem_ids.mpr ht) kv hkv
  · simp [toAbs_reads_of_notMem ht, txn_of_notMem ht]

/-- The new transaction does not change the reads of an old transaction. -/
theorem push_reads_of_mem (hd : (H.push s T).Differentiated) (hr : H.ReadsResolved)
    (ha : a ∈ H) : (H.push s T).toAbs.reads a = H.toAbs.reads a := by
  refine (((toAbs_mono (le_push H s T) hd).2.2 a).eq_of_length_le ?_).symm
  rw [length_reads hr, toAbs_reads, txn_push_of_mem s T ha]
  exact List.length_filterMap_le _ _

/-- A write-read edge to an old transaction is an old edge. -/
theorem push_wr_of_ne (hd : (H.push s T).Differentiated) (hr : H.ReadsResolved)
    (hb : b ≠ H.nextId s) (h : (H.push s T).toAbs.wr a b) : H.toAbs.wr a b := by
  obtain ⟨x, hx, -⟩ := List.mem_map.mp h
  have hmem : b ∈ H := (mem_push.mp (mem_of_mem_reads hx)).resolve_right hb
  unfold AbsHistory.wr at h ⊢
  rwa [push_reads_of_mem hd hr hmem] at h

/-- An edge of `so ∪ wr` to an old transaction is an old edge. -/
theorem push_rel_of_ne (hd : (H.push s T).Differentiated) (hr : H.ReadsResolved)
    (hb : b ≠ H.nextId s) (h : (H.push s T).toAbs.rel a b) : H.toAbs.rel a b :=
  h.imp (push_so_of_ne hb) (push_wr_of_ne hd hr hb)

/-- The two ends of an edge of `so ∪ wr` are in the history. -/
theorem mem_of_rel (h : H.toAbs.rel a b) : a ∈ H ∧ b ∈ H :=
  ⟨mem_ids.mp ((toAbs_support H).rel_left h), mem_ids.mp ((toAbs_support H).rel_right h)⟩

/-- The two ends of a path of `so ∪ wr` are in the history. -/
theorem mem_of_transGen_rel (h : TransGen H.toAbs.rel a b) : a ∈ H ∧ b ∈ H := by
  obtain ⟨_, hac, -⟩ := TransGen.head'_iff.mp h
  obtain ⟨_, -, hcb⟩ := TransGen.tail'_iff.mp h
  exact ⟨(mem_of_rel hac).1, (mem_of_rel hcb).2⟩

/-- A path of `so ∪ wr` to an old transaction is an old path. -/
theorem push_transGen_of_ne (hd : (H.push s T).Differentiated) (hr : H.ReadsResolved)
    (hb : b ≠ H.nextId s) (h : TransGen (H.push s T).toAbs.rel a b) :
    TransGen H.toAbs.rel a b := by
  induction h with
  | single hab => exact TransGen.single (push_rel_of_ne hd hr hb hab)
  | tail _ hcb ih =>
    have hcb' := push_rel_of_ne hd hr hb hcb
    exact (ih (ne_nextId_of_mem (mem_of_rel hcb').1)).tail hcb'

/-- The two ends of a saturation edge are in the history. -/
theorem mem_of_saturation (h : H.toAbs.saturation I a b) : a ∈ H ∧ b ∈ H := by
  rcases h with h | ⟨t₃, j, k, hj, -, hw, -⟩
  · exact mem_of_rel h
  · exact ⟨mem_of_toAbs_writes hw, writer_mem_of_mem_reads (List.mem_of_getElem? hj)⟩

omit [DecidableEq κ] in
/-- The source of a premise of a weak level is a predecessor of the reader by `so ∪ wr`. -/
theorem transGen_of_premise (hI : I ≤ .cc) {τ : Type*} {G : AbsHistory τ κ}
    {co : τ → τ → Prop} {u₂ u₃ : τ} {j : ℕ} (hp : I.premise G co u₂ u₃ j) :
    TransGen G.rel u₂ u₃ :=
  Level.premise_mono (co := TransGen G.rel) (j := j) (J := .cc)
    (fun _ _ h => TransGen.single h) hI (Level.premise_static hI G co _ u₂ u₃ j hp)

end General

/-! ### Locality for one new transaction of a history -/

section Push

variable {H : History κ ν} {s : ℕ} {T : Txn κ ν} {a b t₁ t₂ t₃ : TxnId}

/-- If an edge of `so ∪ wr` leaves the new transaction, the new transaction reads from itself. -/
theorem wr_self_of_push_rel_nextId (hd : (H.push s T).Differentiated) (hr : H.ReadsResolved)
    (h : (H.push s T).toAbs.rel (H.nextId s) b) :
    (H.push s T).toAbs.wr (H.nextId s) (H.nextId s) := by
  by_cases hb : b = H.nextId s
  · subst hb
    exact h.resolve_left not_push_so_nextId
  · exact absurd (mem_of_rel (push_rel_of_ne hd hr hb h)).1 (nextId_notMem H s)

/-- An old reader gives only old inferred edges. -/
theorem push_inferredBy_of_ne (hI : I ≤ .cc) (hd : (H.push s T).Differentiated)
    (hr : H.ReadsResolved) (h₃ : t₃ ≠ H.nextId s)
    (h : inferredBy I (H.push s T).toAbs t₃ t₂ t₁) : inferredBy I H.toAbs t₃ t₂ t₁ := by
  obtain ⟨j, k, hj, hne, hw, hp⟩ := h
  have hmem₃ : t₃ ∈ H :=
    (mem_push.mp (mem_of_mem_reads (List.mem_of_getElem? hj))).resolve_right h₃
  have hreads := push_reads_of_mem hd hr hmem₃
  have hmem₂ : t₂ ∈ H :=
    (mem_of_transGen_rel (push_transGen_of_ne hd hr h₃ (transGen_of_premise hI hp))).1
  refine ⟨j, k, hreads ▸ hj, hne, ?_, ?_⟩
  · rw [toAbs_writes_iff, txn_push_of_mem s T hmem₂] at hw
    exact hw
  · cases I with
    | rc =>
      obtain ⟨i, hij, hi⟩ := hp
      exact ⟨i, hij, hreads ▸ hi⟩
    | ra => exact push_rel_of_ne hd hr h₃ hp
    | cc => exact push_transGen_of_ne hd hr h₃ hp
    | pc => exact absurd hI (by decide)
    | si => exact absurd hI (by decide)
    | ser => exact absurd hI (by decide)

/-- **Locality** for one new transaction at the end of one session. -/
theorem saturation_push_iff (hI : I ≤ .cc) (hd : (H.push s T).Differentiated)
    (hr : H.ReadsResolved) :
    (H.push s T).toAbs.saturation I a b ↔
      H.toAbs.saturation I a b ∨
      (b = H.nextId s ∧ (H.push s T).so a (H.nextId s)) ∨
      (b = H.nextId s ∧ (H.push s T).toAbs.wr a (H.nextId s)) ∨
      inferredBy I (H.push s T).toAbs (H.nextId s) a b := by
  constructor
  · rintro (h | ⟨t₃, h⟩)
    · by_cases hb : b = H.nextId s
      · subst hb
        exact h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩))
          (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))
      · exact Or.inl (Or.inl (push_rel_of_ne hd hr hb h))
    · by_cases h₃ : t₃ = H.nextId s
      · subst h₃
        exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inl (Or.inr ⟨t₃, push_inferredBy_of_ne hI hd hr h₃ h⟩)
  · rintro (h | ⟨rfl, h⟩ | ⟨rfl, h⟩ | h)
    · exact saturation_mono (toAbs_mono (le_push H s T) hd) _ _ h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact h.saturation

/-- If a saturation edge leaves the new transaction, the new transaction reads from itself. -/
theorem wr_self_of_saturation_nextId (hI : I ≤ .cc) (hd : (H.push s T).Differentiated)
    (hr : H.ReadsResolved) (h : (H.push s T).toAbs.saturation I (H.nextId s) b) :
    (H.push s T).toAbs.wr (H.nextId s) (H.nextId s) := by
  rcases (saturation_push_iff hI hd hr).mp h with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨j, k, -, -, -, hp⟩
  · exact absurd (mem_of_saturation h).1 (nextId_notMem H s)
  · exact absurd h not_push_so_nextId
  · exact h
  · obtain ⟨c, hc, -⟩ := TransGen.head'_iff.mp (transGen_of_premise hI hp)
    exact wr_self_of_push_rel_nextId hd hr hc

/-- If the new transaction reads from itself, one of its external reads has the value of its own
last write. -/
theorem exists_extRead_of_wr_self (h : (H.push s T).toAbs.wr (H.nextId s) (H.nextId s)) :
    ∃ kv ∈ T.extReads, T.lastWrite kv.1 = some kv.2 := by
  obtain ⟨k, hk⟩ := AbsHistory.wr_iff.mp h
  obtain ⟨v, hv, hw⟩ := mem_toAbs_reads.mp hk
  have hlast := lastWrite_of_writer? hw
  rw [txn_push_nextId] at hv hlast
  exact ⟨(k, v), hv, hlast⟩

end Push

/-! ### Locality for the arrivals of an input -/

variable {l : List (Arrival κ ν)} {a : Arrival κ ν} {u v : TxnId}

/-- The identifier of the transaction of the arrival `a` after the arrivals `l`. -/
def newId (l : List (Arrival κ ν)) (a : Arrival κ ν) : TxnId := (ofTrace l).nextId a.sid

/-- The history after one more arrival is differentiated, and the old reads have a writer. -/
theorem push_of_prefixResolved (hw : Admissible.prefixResolved (l ++ [a])) :
    ((ofTrace l).push a.sid a.txn).Differentiated ∧ (ofTrace l).ReadsResolved := by
  refine ⟨?_, (hw.of_prefix (List.prefix_append _ _)).readsResolved⟩
  have h := hw.differentiated
  rwa [ofTrace_concat] at h

/--
**Locality.** Let `l ++ [a]` satisfy `prefixResolved`, let `t` be the new transaction, and let
`I ≤ cc`. The saturation relation after the arrival contains exactly these edges:

* the old edges;
* the session edges into `t`;
* the write-read edges into `t`;
* the inferred edges that `t` gives as the reader.
-/
theorem saturation_concat_iff (hI : I ≤ .cc) (hw : Admissible.prefixResolved (l ++ [a])) :
    (ofTrace (l ++ [a])).toAbs.saturation I u v ↔
      (ofTrace l).toAbs.saturation I u v ∨
      (v = newId l a ∧ (ofTrace (l ++ [a])).so u (newId l a)) ∨
      (v = newId l a ∧ (ofTrace (l ++ [a])).toAbs.wr u (newId l a)) ∨
      inferredBy I (ofTrace (l ++ [a])).toAbs (newId l a) u v := by
  obtain ⟨hd, hr⟩ := push_of_prefixResolved hw
  rw [ofTrace_concat]
  exact saturation_push_iff hI hd hr

/-- **Locality** (`saturation_concat_iff`) for writer-first inputs. -/
theorem saturation_concat_iff_of_writerFirst (hI : I ≤ .cc)
    (hw : Admissible.writerFirst (l ++ [a])) :
    (ofTrace (l ++ [a])).toAbs.saturation I u v ↔
      (ofTrace l).toAbs.saturation I u v ∨
      (v = newId l a ∧ (ofTrace (l ++ [a])).so u (newId l a)) ∨
      (v = newId l a ∧ (ofTrace (l ++ [a])).toAbs.wr u (newId l a)) ∨
      inferredBy I (ofTrace (l ++ [a])).toAbs (newId l a) u v :=
  saturation_concat_iff hI hw.prefixResolved

/--
**Locality, as a list of cases.** Let `l ++ [a]` satisfy `prefixResolved`, let `t` be the new
transaction, and let `I ≤ cc`. Each edge `(u, v)` of the new saturation relation satisfies one of
these conditions:

* it is an old edge;
* it is a session edge, and `v` is `t`;
* it is a write-read edge, and `v` is `t`;
* it is an inferred edge, `v` is a writer that `t` reads, and the premise holds with `t` as the
  reader.
-/
theorem saturation_concat_cases (hI : I ≤ .cc) (hw : Admissible.prefixResolved (l ++ [a]))
    (h : (ofTrace (l ++ [a])).toAbs.saturation I u v) :
    (ofTrace l).toAbs.saturation I u v ∨
      (v = newId l a ∧ (ofTrace (l ++ [a])).so u v) ∨
      (v = newId l a ∧ (ofTrace (l ++ [a])).toAbs.wr u v) ∨
      ((ofTrace (l ++ [a])).toAbs.wr v (newId l a) ∧
        ∃ j k, ((ofTrace (l ++ [a])).toAbs.reads (newId l a))[j]? = some (k, v) ∧ u ≠ v ∧
          (ofTrace (l ++ [a])).toAbs.Writes u k ∧
          I.premise (ofTrace (l ++ [a])).toAbs (fun _ _ => False) u (newId l a) j) := by
  rcases (saturation_concat_iff hI hw).mp h with h' | ⟨hv, h'⟩ | ⟨hv, h'⟩ | h'
  · exact Or.inl h'
  · exact Or.inr (Or.inl ⟨hv, hv ▸ h'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hv, hv ▸ h'⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h'.wr, h'⟩))

/-- **Locality, as a list of cases** (`saturation_concat_cases`) for writer-first inputs. -/
theorem saturation_concat_cases_of_writerFirst (hI : I ≤ .cc)
    (hw : Admissible.writerFirst (l ++ [a]))
    (h : (ofTrace (l ++ [a])).toAbs.saturation I u v) :
    (ofTrace l).toAbs.saturation I u v ∨
      (v = newId l a ∧ (ofTrace (l ++ [a])).so u v) ∨
      (v = newId l a ∧ (ofTrace (l ++ [a])).toAbs.wr u v) ∨
      ((ofTrace (l ++ [a])).toAbs.wr v (newId l a) ∧
        ∃ j k, ((ofTrace (l ++ [a])).toAbs.reads (newId l a))[j]? = some (k, v) ∧ u ≠ v ∧
          (ofTrace (l ++ [a])).toAbs.Writes u k ∧
          I.premise (ofTrace (l ++ [a])).toAbs (fun _ _ => False) u (newId l a) j) :=
  saturation_concat_cases hI hw.prefixResolved h

/-- Let `l ++ [a]` satisfy `prefixResolved`, and let `I ≤ cc`. The inferred edges after the arrival
are the union of the old inferred edges and the edges that the new transaction gives. The two sets
can have common edges. -/
theorem inferred_concat_iff (hI : I ≤ .cc) (hw : Admissible.prefixResolved (l ++ [a])) :
    (ofTrace (l ++ [a])).toAbs.inferred I.premise u v ↔
      (ofTrace l).toAbs.inferred I.premise u v ∨
        inferredBy I (ofTrace (l ++ [a])).toAbs (newId l a) u v := by
  obtain ⟨hd, hr⟩ := push_of_prefixResolved hw
  rw [ofTrace_concat]
  constructor
  · rintro ⟨t₃, h⟩
    by_cases h₃ : t₃ = newId l a
    · exact Or.inr (h₃ ▸ h)
    · exact Or.inl ⟨t₃, push_inferredBy_of_ne hI hd hr h₃ h⟩
  · rintro (h | h)
    · exact inferred_mono (toAbs_mono (le_add _ _) hd) _ _ h
    · exact ⟨_, h⟩

/-- The inferred edges after one arrival (`inferred_concat_iff`) for writer-first inputs. -/
theorem inferred_concat_iff_of_writerFirst (hI : I ≤ .cc)
    (hw : Admissible.writerFirst (l ++ [a])) :
    (ofTrace (l ++ [a])).toAbs.inferred I.premise u v ↔
      (ofTrace l).toAbs.inferred I.premise u v ∨
        inferredBy I (ofTrace (l ++ [a])).toAbs (newId l a) u v :=
  inferred_concat_iff hI hw.prefixResolved

/-! ### The edges that leave the new transaction -/

/-- Let `l ++ [a]` satisfy `prefixResolved`, and let `I ≤ cc`. If a saturation edge leaves the new
transaction, the new transaction is the writer of one of its own external reads. -/
theorem wr_self_of_saturation_new (hI : I ≤ .cc) (hw : Admissible.prefixResolved (l ++ [a]))
    (h : (ofTrace (l ++ [a])).toAbs.saturation I (newId l a) v) :
    (ofTrace (l ++ [a])).toAbs.wr (newId l a) (newId l a) := by
  obtain ⟨hd, hr⟩ := push_of_prefixResolved hw
  rw [ofTrace_concat] at h ⊢
  exact wr_self_of_saturation_nextId hI hd hr h

/-- In a writer-first input, the new transaction does not read from itself. -/
theorem not_wr_self_of_writerFirst (hw : Admissible.writerFirst (l ++ [a])) :
    ¬ (ofTrace (l ++ [a])).toAbs.wr (newId l a) (newId l a) := by
  intro h
  rw [ofTrace_concat] at h
  obtain ⟨kv, hkv, hlast⟩ := exists_extRead_of_wr_self h
  exact (Admissible.writerFirst_iff_prefixResolved_and.mp hw).2 a (by simp) kv hkv hlast

/-- Let `l ++ [a]` satisfy `prefixResolved`, and let `I ≤ cc`. No saturation edge leaves the new
transaction, if the new transaction does not read from itself. -/
theorem not_saturation_new_of_not_wr_self (hI : I ≤ .cc)
    (hw : Admissible.prefixResolved (l ++ [a]))
    (hself : ¬ (ofTrace (l ++ [a])).toAbs.wr (newId l a) (newId l a)) :
    ¬ (ofTrace (l ++ [a])).toAbs.saturation I (newId l a) v :=
  fun h => hself (wr_self_of_saturation_new hI hw h)

/-- **No saturation edge leaves the new transaction** of a writer-first input, for `I ≤ cc`. -/
theorem not_saturation_new (hI : I ≤ .cc) (hw : Admissible.writerFirst (l ++ [a])) :
    ¬ (ofTrace (l ++ [a])).toAbs.saturation I (newId l a) v :=
  not_saturation_new_of_not_wr_self hI hw.prefixResolved (not_wr_self_of_writerFirst hw)

/-- Let `l ++ [a]` satisfy `prefixResolved`, and let `I ≤ cc`. No saturation edge leaves the new
transaction, if the new history satisfies `I`. -/
theorem not_saturation_new_of_sat (hI : I ≤ .cc) (hw : Admissible.prefixResolved (l ++ [a]))
    (hs : ofTrace (l ++ [a]) ⊨ I) :
    ¬ (ofTrace (l ++ [a])).toAbs.saturation I (newId l a) v :=
  not_saturation_new hI (hw.writerFirst_of_sat hs)

end IsolationMonitoring.Incremental
