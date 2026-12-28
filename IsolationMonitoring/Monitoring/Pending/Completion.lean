module

public import IsolationMonitoring.Monitoring.Pending.Embedding
public import IsolationMonitoring.Monitoring.Trace

/-!
# The completion of a history

A history can have external reads with no writer. The completion adds one new transaction in one
new session for each missing value. The new transaction writes the missing value and has no
other operation. This file shows that the completion is the best case. If some differentiated and
well-formed extension of the history satisfies a level, then the completion satisfies the level.
The extension must be differentiated. The theorem `completion_needs_differentiated` (file
`Pending/Examples.lean`) gives a counterexample without this condition.

The proof uses a map from the completion to the extension. The map sends each new transaction to
the transaction that writes the missing value in the extension.

## Main definitions

* `missing H`: the missing values of `H`. A pair `(k, v)` is missing if two conditions hold. Some
  transaction of `H` has an external read of the value `v` of key `k`. The value `v` is not the last
  write of `k` in any transaction of `H`. The list has no duplicate.
* `writerOf kv`: the transaction that writes one value and has no other operation.
* `fill n L`: one arrival `writerOf kv` for each element `kv` of the list `L`, each in one session,
  from the session index `n`.
* `fillers H`: the new transactions as arrivals, each in one new session.
* `completion H`: the history `H` with the new transactions.

## Main statements

* `missing_eq_nil_iff`: a history has no missing value if and only if each external read has a
  writer. Then the completion is the history (`completion_eq_self`).
* `le_completion`: each history is a prefix of its completion.
* `completion_differentiated`, `completion_intConsistent`, `completion_readsResolved`: the
  completion of a differentiated and internally consistent history is differentiated and
  well-formed.
* `completion_sat_of_extension`: if a differentiated extension that resolves all reads of `H`
  satisfies `I`, then the completion of `H` satisfies `I`. This holds for all six levels.
* `exists_sat_extension_iff`: two statements about a history are equivalent. The history has a
  differentiated and well-formed extension that satisfies `I`. The history is differentiated and
  internally consistent, and its completion satisfies `I`.
-/

@[expose] public section

namespace IsolationMonitoring.Pending

open History

variable {κ ν : Type}

/-- The transaction that writes the value `kv.2` to the key `kv.1` and has no other operation. -/
def writerOf (kv : κ × ν) : Txn κ ν := ⟨[.write kv.1 kv.2]⟩

theorem writerOf_injective : Function.Injective (writerOf : κ × ν → Txn κ ν) := by
  rintro ⟨k, v⟩ ⟨k', v'⟩ h
  simpa [writerOf] using h

/-- One new session for each element of the list `L`, from the session index `n`. -/
def fill (n : ℕ) (L : List (κ × ν)) : List (Arrival κ ν) :=
  L.mapIdx fun i kv => ⟨n + i, writerOf kv⟩

theorem fill_concat (n : ℕ) (L : List (κ × ν)) (kv : κ × ν) :
    fill n (L ++ [kv]) = fill n L ++ [⟨n + L.length, writerOf kv⟩] := by
  simp [fill, List.mapIdx_append]

/-- The transactions of a history after the addition of one new session for each element. -/
theorem foldl_add_fill (H : History κ ν) (L : List (κ × ν)) :
    (∀ t, t ∈ (fill H.sessions.length L).foldl add H ↔
      t ∈ H ∨ ∃ i < L.length, t = ⟨H.sessions.length + i, 0⟩) ∧
    ∀ i (h : i < L.length),
      ((fill H.sessions.length L).foldl add H).txn ⟨H.sessions.length + i, 0⟩ =
        writerOf L[i] := by
  induction L using List.reverseRecOn with
  | nil => simp [fill]
  | append_singleton L kv ih =>
    obtain ⟨hmem, htxn⟩ := ih
    rw [fill_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, add]
    generalize hG : (fill H.sessions.length L).foldl add H = G at hmem htxn
    have hnext : G.nextId (H.sessions.length + L.length) = ⟨H.sessions.length + L.length, 0⟩ := by
      have hnot : (⟨H.sessions.length + L.length, 0⟩ : TxnId) ∉ G := by
        intro h
        rcases (hmem _).mp h with h | ⟨i, hi, h⟩
        · have := sid_lt_of_mem h
          simp only at this
          omega
        · simp only [TxnId.mk.injEq, and_true] at h
          omega
      have hlen : (G.session (H.sessions.length + L.length)).length = 0 := by
        simpa [mem_def] using hnot
      simp [nextId, hlen]
    constructor
    · intro t
      rw [mem_push, hmem, hnext, List.length_append, List.length_singleton, or_assoc]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨L.length, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact Or.inl ⟨i, hi, rfl⟩
        · exact Or.inr rfl
    · intro i hi
      rw [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · rw [txn_push_of_mem _ _ ((hmem _).mpr (Or.inr ⟨i, hi', rfl⟩)), htxn i hi',
          List.getElem_append_left hi']
      · rw [← hnext, txn_push_nextId]
        simp

variable [DecidableEq κ]

theorem lastWrite_writerOf {kv : κ × ν} {k : κ} {v : ν} :
    (writerOf kv).lastWrite k = some v ↔ kv = (k, v) := by
  obtain ⟨k', v'⟩ := kv
  by_cases h : k = k'
  · subst h
    simp [writerOf, Txn.lastWrite, Txn.bufAux]
  · simp [writerOf, Txn.lastWrite, Txn.bufAux, h, Ne.symm h]

theorem extReads_writerOf (kv : κ × ν) : (writerOf kv).extReads = [] := rfl

variable [DecidableEq ν]

theorem intConsistent_writerOf (kv : κ × ν) : (writerOf kv).IntConsistent := rfl

/--
The missing values of `H`. A pair `(k, v)` is in the list if two conditions hold. Some transaction
of `H` has an external read of the value `v` of key `k`. The value `v` is not the last write of `k`
in any transaction of `H`.

A read after a write of the same key in the same transaction is not external, and it does not give
a missing value. A write that the same transaction overwrites is not a last write. Thus a value can
be missing although some transaction writes it (`missing_overwritten` in `Pending/Examples.lean`).
-/
def missing (H : History κ ν) : List (κ × ν) :=
  ((H.ids.flatMap fun t => (H.txn t).extReads).filter fun kv =>
    (H.writer? kv.1 kv.2).isNone).dedup

/-- The arrivals that write the missing values: one new session for each missing value. -/
def fillers (H : History κ ν) : List (Arrival κ ν) := fill H.sessions.length (missing H)

/-- The history `H` with one new transaction for each missing value. -/
def completion (H : History κ ν) : History κ ν := (fillers H).foldl add H

variable {H H' : History κ ν} {I : Level}

theorem mem_missing {kv : κ × ν} : kv ∈ missing H ↔
    (∃ t ∈ H, kv ∈ (H.txn t).extReads) ∧ H.writer? kv.1 kv.2 = none := by
  simp [missing]

/-- A history with no unresolved read has no missing value. -/
theorem missing_eq_nil_iff : missing H = [] ↔ H.ReadsResolved := by
  simp only [List.eq_nil_iff_forall_not_mem, mem_missing, not_and, forall_exists_index, and_imp,
    ReadsResolved, mem_ids, Option.isSome_iff_ne_none, ne_eq]
  exact ⟨fun h t ht kv hkv => h kv t ht hkv, fun h kv t ht hkv => h t ht kv hkv⟩

/-- The completion of a history with no unresolved read is the history. -/
theorem completion_eq_self (h : H.ReadsResolved) : completion H = H := by
  simp [completion, fillers, fill, missing_eq_nil_iff.mpr h]

theorem le_completion (H : History κ ν) : H ≤ completion H := le_foldl_add H _

theorem mem_completion {t : TxnId} : t ∈ completion H ↔
    t ∈ H ∨ ∃ i < (missing H).length, t = ⟨H.sessions.length + i, 0⟩ :=
  (foldl_add_fill H (missing H)).1 t

/-- A new transaction of the completion writes one missing value. -/
theorem exists_missing_of_new {t : TxnId} (ht : t ∈ completion H) (hn : t ∉ H) :
    ∃ kv ∈ missing H, (completion H).txn t = writerOf kv := by
  rcases mem_completion.mp ht with h | ⟨i, hi, rfl⟩
  · exact absurd h hn
  · exact ⟨_, List.getElem_mem hi, (foldl_add_fill H (missing H)).2 i hi⟩

/-- The completion has a writer for each missing value. -/
theorem exists_writer_of_missing {kv : κ × ν} (h : kv ∈ missing H) :
    ∃ t ∈ completion H, (completion H).txn t = writerOf kv := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨_, mem_completion.mpr (Or.inr ⟨i, hi, rfl⟩), (foldl_add_fill H (missing H)).2 i hi⟩

/-- Two new transactions of the completion are different. -/
theorem new_injective {a b : TxnId} (ha : a ∈ completion H) (hb : b ∈ completion H)
    (hna : a ∉ H) (hnb : b ∉ H) (h : (completion H).txn a = (completion H).txn b) : a = b := by
  rcases mem_completion.mp ha with h' | ⟨i, hi, rfl⟩
  · exact absurd h' hna
  rcases mem_completion.mp hb with h' | ⟨j, hj, rfl⟩
  · exact absurd h' hnb
  have hfill := (foldl_add_fill H (missing H)).2
  have h' := writerOf_injective ((hfill i hi).symm.trans (h.trans (hfill j hj)))
  rw [(List.nodup_dedup _).getElem_inj_iff.mp h']

/-- The completion adds no session order edge. -/
theorem so_of_completion {a b : TxnId} (h : (completion H).so a b) : H.so a b := by
  refine ⟨h.1, h.2.1, ?_⟩
  rcases mem_completion.mp h.2.2 with hb | ⟨i, -, rfl⟩
  · exact hb
  · exact absurd h.2.1 (Nat.not_lt_zero _)

/-- The completion of a differentiated history is differentiated. -/
theorem completion_differentiated (hd : H.Differentiated) : (completion H).Differentiated := by
  have key : ∀ a ∈ H, ∀ b ∈ completion H, b ∉ H → ∀ k v,
      ((completion H).txn a).lastWrite k = some v →
        ((completion H).txn b).lastWrite k ≠ some v := by
    intro a ha b hb hnb k v hav hbv
    obtain ⟨kv, hkv, hT⟩ := exists_missing_of_new hb hnb
    rw [hT, lastWrite_writerOf] at hbv
    subst hbv
    rw [txn_of_le (le_completion H) ha] at hav
    exact writer?_eq_none_iff.mp (mem_missing.mp hkv).2 a ha hav
  refine differentiated_iff.mpr fun a ha b hb k v hav hbv => ?_
  by_cases hna : a ∈ H <;> by_cases hnb : b ∈ H
  · rw [txn_of_le (le_completion H) hna] at hav
    rw [txn_of_le (le_completion H) hnb] at hbv
    exact differentiated_iff.mp hd a hna b hnb k v hav hbv
  · exact absurd hbv (key a hna b hb hnb k v hav)
  · exact absurd hav (key b hnb a ha hna k v hbv)
  · refine new_injective ha hb hna hnb ?_
    obtain ⟨kv, -, hT⟩ := exists_missing_of_new ha hna
    obtain ⟨kv', -, hT'⟩ := exists_missing_of_new hb hnb
    rw [hT, lastWrite_writerOf] at hav
    rw [hT', lastWrite_writerOf] at hbv
    rw [hT, hT', hav, hbv]

/-- The completion of an internally consistent history is internally consistent. -/
theorem completion_intConsistent (hc : H.IntConsistent) : (completion H).IntConsistent := by
  intro t ht
  rw [mem_ids] at ht
  by_cases hn : t ∈ H
  · rw [txn_of_le (le_completion H) hn]
    exact hc t (mem_ids.mpr hn)
  · obtain ⟨kv, -, hT⟩ := exists_missing_of_new ht hn
    rw [hT]
    exact intConsistent_writerOf kv

/-- Each external read of the completion has a writer. -/
theorem completion_readsResolved (H : History κ ν) : (completion H).ReadsResolved := by
  intro t ht kv hkv
  rw [mem_ids] at ht
  rw [writer?_isSome_iff]
  by_cases hn : t ∈ H
  · rw [txn_of_le (le_completion H) hn] at hkv
    cases hw : H.writer? kv.1 kv.2 with
    | some w =>
      have hwm := mem_of_writer? hw
      refine ⟨w, mem_of_le (le_completion H) hwm, ?_⟩
      rw [txn_of_le (le_completion H) hwm]
      exact lastWrite_of_writer? hw
    | none =>
      obtain ⟨w, hwm, hT⟩ := exists_writer_of_missing (mem_missing.mpr ⟨⟨t, hn, hkv⟩, hw⟩)
      exact ⟨w, hwm, by rw [hT, lastWrite_writerOf]⟩
  · obtain ⟨kv', -, hT⟩ := exists_missing_of_new ht hn
    rw [hT, extReads_writerOf] at hkv
    exact absurd hkv List.not_mem_nil

/--
**The completion is the best case.** Let `H'` be a differentiated extension of `H`. Let each
missing value of `H` be the last write of its key in some transaction of `H'`. If `H'` satisfies
`I`, then the completion of `H` satisfies `I`. The transactions of `H'` that are not in `H` can have
arbitrary operations, and they can be in the sessions of `H`.
-/
theorem completion_sat_of_extension (h : H ≤ H') (hd : H'.Differentiated)
    (hw : ∀ kv ∈ missing H, ∃ t ∈ H', (H'.txn t).lastWrite kv.1 = some kv.2) (hs : H' ⊨ I) :
    completion H ⊨ I := by
  have hdc := completion_differentiated (hd.of_le h)
  have hle := le_completion H
  -- The map sends a new transaction to the writer of the missing value in `H'`.
  have hex : ∀ t, ∃ u, (t ∈ H → u = t) ∧ (t ∉ completion H → u = t) ∧
      (t ∈ completion H → t ∉ H → u ∉ H ∧ ∃ kv, (completion H).txn t = writerOf kv ∧
        u ∈ H' ∧ (H'.txn u).lastWrite kv.1 = some kv.2) := by
    intro t
    by_cases ht : t ∈ H
    · exact ⟨t, fun _ => rfl, fun _ => rfl, fun _ hn => absurd ht hn⟩
    by_cases htc : t ∈ completion H
    · obtain ⟨kv, hkv, hT⟩ := exists_missing_of_new htc ht
      obtain ⟨u, hu, huw⟩ := hw kv hkv
      refine ⟨u, fun h => absurd h ht, fun hn => absurd htc hn,
        fun _ _ => ⟨fun huH => ?_, kv, hT, hu, huw⟩⟩
      rw [txn_of_le h huH] at huw
      exact writer?_eq_none_iff.mp (mem_missing.mp hkv).2 u huH huw
    · exact ⟨t, fun _ => rfl, fun _ => rfl, fun hc => absurd hc htc⟩
  choose f hold hout hnew using hex
  have hlast : ∀ {t k v}, t ∈ completion H → ((completion H).txn t).lastWrite k = some v →
      f t ∈ H' ∧ (H'.txn (f t)).lastWrite k = some v := by
    intro t k v ht hv
    by_cases hn : t ∈ H
    · rw [hold t hn, txn_of_le h hn, ← txn_of_le hle hn]
      exact ⟨mem_of_le h hn, hv⟩
    · obtain ⟨-, kv, hT, hu, huw⟩ := hnew t ht hn
      rw [hT, lastWrite_writerOf] at hv
      subst hv
      exact ⟨hu, huw⟩
  have hreader : ∀ {b}, (completion H).toAbs.reads b ≠ [] → b ∈ H := by
    intro b hb
    by_contra hn
    by_cases hbc : b ∈ completion H
    · obtain ⟨kv, -, hT⟩ := exists_missing_of_new hbc hn
      exact hb (by rw [toAbs_reads, hT, extReads_writerOf, List.filterMap_nil])
    · exact hb (toAbs_reads_of_notMem hbc)
  refine Embeds.sat (f := f) (H' := H'.toAbs) ?_ hs
  constructor
  · intro a b hab
    have hab' := so_of_completion hab
    rw [hold a hab'.mem_left, hold b hab'.mem_right]
    exact so_of_le h hab'
  · intro t k hk
    have ht := mem_of_toAbs_writes hk
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hk)
    exact Txn.writes_of_lastWrite (hlast ht hv).2
  · intro t
    by_cases ht : (completion H).toAbs.reads t = []
    · rw [ht]
      exact List.nil_sublist _
    have htH := hreader ht
    rw [hold t htH, toAbs_reads, toAbs_reads, txn_of_le hle htH, txn_of_le h htH,
      List.map_filterMap]
    refine List.filterMap_sublist_of_imp (fun kv x hx => ?_) _
    simp only [resolve, Option.map_eq_some_iff] at hx ⊢
    obtain ⟨-, ⟨w, hw', rfl⟩, rfl⟩ := hx
    exact ⟨f w, (writer?_eq_some_iff hd).mpr
      (hlast (mem_of_writer? hw') (lastWrite_of_writer? hw')), rfl⟩
  · intro t₁ t₂ t₃ k h₁ h₂ heq
    obtain ⟨v, -, hv⟩ := mem_toAbs_reads.mp h₁
    have ht₁ := mem_of_writer? hv
    have ht₂ := mem_of_toAbs_writes h₂
    obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr h₂)
    have e₁ := (hlast ht₁ (lastWrite_of_writer? hv)).2
    have e₂ := (hlast ht₂ hv₂).2
    rw [heq, e₁, Option.some.injEq] at e₂
    subst e₂
    exact hdc.eq ht₂ ht₁ hv₂ (lastWrite_of_writer? hv)
  · intro a b hb heq
    have hbH := hreader hb
    rw [hold b hbH] at heq
    by_cases ha : a ∈ H
    · rw [← hold a ha, heq]
    by_cases hac : a ∈ completion H
    · exact absurd (heq ▸ hbH) (hnew a hac ha).1
    · rw [← hout a hac, heq]

/--
**The exact rule for histories.** Two statements are equivalent. The history `H` has a
differentiated and well-formed extension that satisfies `I`. The history `H` is differentiated and
internally consistent, and the completion of `H` satisfies `I`. This holds for all six levels.
-/
theorem exists_sat_extension_iff :
    (∃ H' : History κ ν, H ≤ H' ∧ H'.Differentiated ∧ H'.WellFormed ∧ H' ⊨ I) ↔
      H.Differentiated ∧ H.IntConsistent ∧ completion H ⊨ I := by
  constructor
  · rintro ⟨H', h, hd, ⟨hc, hr⟩, hs⟩
    refine ⟨hd.of_le h, hc.of_le h, completion_sat_of_extension h hd (fun kv hkv => ?_) hs⟩
    obtain ⟨⟨t, ht, hkv⟩, -⟩ := mem_missing.mp hkv
    refine writer?_isSome_iff.mp (hr t (mem_ids.mpr (mem_of_le h ht)) kv ?_)
    rwa [txn_of_le h ht]
  · rintro ⟨hd, hc, hs⟩
    exact ⟨completion H, le_completion H, completion_differentiated hd,
      ⟨completion_intConsistent hc, completion_readsResolved H⟩, hs⟩

end IsolationMonitoring.Pending
