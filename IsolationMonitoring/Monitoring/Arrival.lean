module

public import IsolationMonitoring.Isolation.Saturation
public import IsolationMonitoring.Monitoring.Trace

/-!
# One more arrival: growth and locality of the saturation relation

This file shows how the relation `so ∪ wr`, the inferred edges, and the saturation relation change
when one more transaction arrives.

## Growth

If the history after the new arrivals is differentiated, the saturation relation only grows. Then
an online checker can keep each edge that it added. If the history is not differentiated, a second
writer of the same value can change the writer of an old read. The theorem
`Incremental.growth_needs_differentiated` in `Monitoring/Incremental/Examples.lean` gives an
example.

## Locality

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

* `Incremental.inferredBy I H t₃`: the inferred edges that the reader `t₃` gives.
* `Incremental.newId l a`: the identifier of the transaction of the arrival `a` after the
  arrivals `l`.

## Main statements

* `Incremental.saturation_ofTrace_mono`: **growth.** Let `l₁` be a prefix of `l₂`, and let the
  history of `l₂` be differentiated. Then each saturation edge of `ofTrace l₁` is a saturation
  edge of `ofTrace l₂`.
* `Incremental.push_reads_of_mem`, `Incremental.push_rel_of_ne`,
  `Incremental.push_transGen_of_ne`: a new transaction does not change the reads and the
  predecessors of an old transaction.
* `Incremental.saturation_push_iff`: **locality** for a new transaction at the end of one session of
  a history. The new history must be differentiated, and the old external reads must have writers.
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

* `Incremental.not_rel_nextId`, `Incremental.not_transGen_nextId` exclude outgoing edges of
  `so ∪ wr` and paths of the saturated relation at weak levels on writer-first inputs.

The names with `_of_writerFirst` give the same statements for writer-first inputs. The file
`Monitoring/Incremental/Examples.lean` contains examples that need the conditions. The file
`Monitoring/GoodArrival.lean` gives the new edges in an explicit form for a checker that does
not keep the full history.
-/

@[expose] public section

namespace IsolationMonitoring.Incremental

open History Relation

/-! ### The inferred edges of one reader -/

section Reader

variable {τ κ : Type*} {H H₁ H₂ : AbsHistory τ κ} {I : Level} {t₁ t₂ t₃ : τ}

/--
The inferred edges `(t₂, t₁)` that the reader `t₃` gives. Such an edge has three conditions:

* `t₃` reads a key from `t₁`;
* the transaction `t₂ ≠ t₁` writes the key;
* the premise of the level holds for `t₂` and this read.
-/
def inferredBy (I : Level) (H : AbsHistory τ κ) (t₃ t₂ t₁ : τ) : Prop :=
  ∃ j k, (H.reads t₃)[j]? = some (k, t₁) ∧ t₂ ≠ t₁ ∧ H.Writes t₂ k ∧
    I.premise H (fun _ _ => False) t₂ t₃ j

/-- An inferred edge is an edge that some reader gives. -/
theorem inferred_iff : H.inferred I.premise t₂ t₁ ↔ ∃ t₃, inferredBy I H t₃ t₂ t₁ := Iff.rfl

/-- An edge that a reader gives is an edge of the saturation relation. -/
theorem inferredBy.saturation (h : inferredBy I H t₃ t₂ t₁) : H.saturation I t₂ t₁ :=
  Or.inr ⟨t₃, h⟩

/-- The target of an edge that a reader gives is a writer that the reader reads. -/
theorem inferredBy.wr (h : inferredBy I H t₃ t₂ t₁) : H.wr t₁ t₃ := by
  obtain ⟨j, k, hr, -⟩ := h
  exact AbsHistory.wr_of_getElem? hr

/-- The edges that a reader gives are monotone in the history. -/
theorem inferredBy.mono (h : H₁ ≤ H₂) (hi : inferredBy I H₁ t₃ t₂ t₁) :
    inferredBy I H₂ t₃ t₂ t₁ := by
  obtain ⟨j, k, hr, hne, hw, hp⟩ := hi
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp (h.2.2 t₃)
  exact ⟨f j, k, by rw [← hf j]; exact hr, hne, hw.mono h,
    Level.premise_mono_history h f hf hp⟩

end Reader

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {I : Level}

/-! ### Growth for the arrivals of an input -/

/--
**Growth.** Let `l₁` be a prefix of `l₂`, and let the history of `l₂` be differentiated. Then
each saturation edge of `ofTrace l₁` is a saturation edge of `ofTrace l₂`.
-/
theorem saturation_ofTrace_mono {l₁ l₂ : List (Arrival κ ν)} {I : Level} (hpre : l₁ <+: l₂)
    (hd : (ofTrace l₂).Differentiated) :
    (ofTrace l₁).toAbs.saturation I ≤ (ofTrace l₂).toAbs.saturation I :=
  AbsHistory.saturation_mono (toAbs_mono (ofTrace_le_of_prefix hpre) hd)

/-! ### Locality for one new transaction of a history -/

section Push

variable {H : History κ ν} {s : ℕ} {T : Txn κ ν} {a b t₁ t₂ t₃ : TxnId}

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
  h.imp (so_of_so_push hb) (push_wr_of_ne hd hr hb)

/-- A path of `so ∪ wr` to an old transaction is an old path. -/
theorem push_transGen_of_ne (hd : (H.push s T).Differentiated) (hr : H.ReadsResolved)
    (hb : b ≠ H.nextId s) (h : TransGen (H.push s T).toAbs.rel a b) :
    TransGen H.toAbs.rel a b := by
  induction h with
  | single hab => exact TransGen.single (push_rel_of_ne hd hr hb hab)
  | tail _ hcb ih =>
    have hcb' := push_rel_of_ne hd hr hb hcb
    exact (ih (ne_nextId_of_mem (mem_of_rel hcb').1)).tail hcb'

/-- If an edge of `so ∪ wr` leaves the new transaction, the new transaction reads from itself. -/
theorem wr_self_of_push_rel_nextId (hd : (H.push s T).Differentiated) (hr : H.ReadsResolved)
    (h : (H.push s T).toAbs.rel (H.nextId s) b) :
    (H.push s T).toAbs.wr (H.nextId s) (H.nextId s) := by
  by_cases hb : b = H.nextId s
  · subst hb
    exact h.resolve_left not_so_push_nextId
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
    (mem_of_transGen_rel (push_transGen_of_ne hd hr h₃ (Level.transGen_of_premise hI hp))).1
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
    · exact AbsHistory.saturation_mono (toAbs_mono (le_push H s T) hd) _ _ h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact h.saturation

/-- If a saturation edge leaves the new transaction, the new transaction reads from itself. -/
theorem wr_self_of_saturation_nextId (hI : I ≤ .cc) (hd : (H.push s T).Differentiated)
    (hr : H.ReadsResolved) (h : (H.push s T).toAbs.saturation I (H.nextId s) b) :
    (H.push s T).toAbs.wr (H.nextId s) (H.nextId s) := by
  rcases (saturation_push_iff hI hd hr).mp h with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨j, k, -, -, -, hp⟩
  · exact absurd (mem_of_saturation h).1 (nextId_notMem H s)
  · exact absurd h not_so_push_nextId
  · exact h
  · obtain ⟨c, hc, -⟩ := TransGen.head'_iff.mp (Level.transGen_of_premise hI hp)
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
    · exact AbsHistory.inferred_mono (toAbs_mono (le_add _ _) hd) _ _ h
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

/-- In a writer-first input, no edge of `so ∪ wr` starts at the last transaction. -/
theorem not_rel_nextId (h : Admissible.writerFirst (l ++ [a])) (u : TxnId) :
    ¬ (ofTrace (l ++ [a])).toAbs.rel ((ofTrace l).nextId a.sid) u :=
  fun he => not_saturation_new (le_refl Level.cc) h (Or.inl he)

/-- In a writer-first input, the last transaction reaches no transaction in the saturated relation
of a weak level. -/
theorem not_transGen_nextId (hI : I ≤ .cc) (h : Admissible.writerFirst (l ++ [a])) (u : TxnId) :
    ¬ TransGen ((ofTrace (l ++ [a])).toAbs.saturation I) ((ofTrace l).nextId a.sid) u := by
  intro hu
  obtain ⟨_, hw, -⟩ := TransGen.head'_iff.mp hu
  exact not_saturation_new hI h hw

end IsolationMonitoring.Incremental
