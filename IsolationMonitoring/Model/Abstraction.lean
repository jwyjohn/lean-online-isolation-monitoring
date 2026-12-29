module

public import IsolationMonitoring.Model.History
public import IsolationMonitoring.Model.AbsHistory

/-!
# From concrete histories to abstract histories

A black-box checker does not see which transaction wrote the value of a read. It finds the
writer from the value. This file gives this resolution and the abstract history of a concrete
history.

## Main definitions

* `History.writer? H k v`: the first identifier in `H.ids` whose transaction has the last write `v`
  for key `k`. It is `none` if there is no match.
* `History.resolve H kv`: the key of the pair `kv` with the writer of its value, if there is one.
* `History.toAbs H`: the abstract history of `H`. An external read with no writer in `H` is not in
  the abstract history. If a longer history is differentiated, the abstract history of the prefix
  is a sub-history (`History.toAbs_mono`). Then a violation in the prefix is a violation in the
  longer history.
* `History.Differentiated H`: for each key and value, at most one transaction has this value as
  its last write of the key. This is the usual assumption of black-box checking.
* `History.ReadsResolved H`: each external read has a writer in `H`.
* `History.IntConsistent H`: each transaction is internally consistent.
* `History.WellFormed H`: `IntConsistent` and `ReadsResolved`.

## Main statements

* `History.writer?_eq_some_iff`: in a differentiated history, the writer of a value is the
  transaction in the history that has this value as its last write.
* `History.exists_writer_of_writes`: in a differentiated history, each transaction that writes a
  key is the writer of a value of the key.
* `History.toAbs_writes_of_wrK`: the writer of a read writes the key.
* `History.toAbs_mono`: if `H₁ ≤ H₂` and `H₂` is differentiated, then `H₁.toAbs ≤ H₂.toAbs`.
* `History.Differentiated.of_le`, `History.IntConsistent.of_le`: a prefix keeps each of these two
  properties of the longer history.
* `History.differentiated_iff`: a history is differentiated if and only if two transactions with the
  same last write of a key are equal.
* `History.writer?_eq_none_iff`: a value has no writer if and only if it is not the last write of
  the key in any transaction.
* `History.length_reads`: if each external read has a writer, a transaction has the same number of
  abstract reads and external reads.
-/

@[expose] public section

namespace IsolationMonitoring

theorem List.filterMap_sublist_of_imp {α β : Type*} {f g : α → Option β}
    (h : ∀ a b, f a = some b → g a = some b) (l : List α) :
    (l.filterMap f).Sublist (l.filterMap g) := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a l ih =>
    cases hf : f a with
    | none =>
      rw [List.filterMap_cons_none hf]
      cases hg : g a with
      | none => rw [List.filterMap_cons_none hg]; exact ih
      | some b => rw [List.filterMap_cons_some hg]; exact ih.cons _
    | some b =>
      rw [List.filterMap_cons_some hf, List.filterMap_cons_some (h a b hf)]
      exact ih.cons_cons _

namespace History

/-- A filter preserves the result of `filterMap` if it removes only elements that give `none`. -/
theorem filterMap_filter_of_eq_none {α β : Type} (f : α → Option β) (p : α → Bool)
    (L : List α) (h : ∀ x ∈ L, p x = false → f x = none) :
    (L.filter p).filterMap f = L.filterMap f := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases hp : p x = true
    · simp [hp, List.filterMap_cons, ih']
    · have hx := h x List.mem_cons_self (by simpa using hp)
      simp [hp, hx, ih']

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {H H₁ H₂ : History κ ν}
  {t a b : TxnId} {k : κ} {v : ν}

/-- The first identifier in `H.ids` whose transaction has the last write `v` for key `k`. It is
`none` if there is no match. -/
def writer? (H : History κ ν) (k : κ) (v : ν) : Option TxnId :=
  H.ids.find? fun t => (H.txn t).lastWrite k = some v

/-- Replace the value of a read by its writer. -/
def resolve (H : History κ ν) (kv : κ × ν) : Option (κ × TxnId) :=
  (H.writer? kv.1 kv.2).map (Prod.mk kv.1)

/-- The abstract history of a concrete history. -/
def toAbs (H : History κ ν) : AbsHistory TxnId κ where
  so := H.so
  writeKeys t := (H.txn t).writeKeys
  reads t := (H.txn t).extReads.filterMap H.resolve

/-- For each key and value, at most one transaction has this value as its last write of the key. -/
def Differentiated (H : History κ ν) : Prop :=
  ∀ a ∈ H.ids, ∀ b ∈ H.ids, a ≠ b →
    ∀ k ∈ (H.txn a).writeKeys, (H.txn a).lastWrite k ≠ (H.txn b).lastWrite k

/-- Each external read has a writer in the history. -/
def ReadsResolved (H : History κ ν) : Prop :=
  ∀ t ∈ H.ids, ∀ kv ∈ (H.txn t).extReads, (H.writer? kv.1 kv.2).isSome

/-- Each transaction is internally consistent. -/
def IntConsistent (H : History κ ν) : Prop := ∀ t ∈ H.ids, (H.txn t).IntConsistent

/-- Each transaction is internally consistent and each external read has a writer. -/
def WellFormed (H : History κ ν) : Prop := H.IntConsistent ∧ H.ReadsResolved

instance (H : History κ ν) : Decidable H.Differentiated :=
  inferInstanceAs (Decidable (∀ a ∈ H.ids, ∀ b ∈ H.ids, a ≠ b → ∀ k ∈ _, _ ≠ _))

instance (H : History κ ν) : Decidable H.ReadsResolved :=
  inferInstanceAs (Decidable (∀ t ∈ H.ids, ∀ kv ∈ _, _))

instance (H : History κ ν) : Decidable H.IntConsistent :=
  inferInstanceAs (Decidable (∀ t ∈ H.ids, _))

instance (H : History κ ν) : Decidable H.WellFormed :=
  inferInstanceAs (Decidable (_ ∧ _))

omit [DecidableEq ν] in
theorem Differentiated.eq (hd : H.Differentiated) (ha : a ∈ H) (hb : b ∈ H)
    (hav : (H.txn a).lastWrite k = some v) (hbv : (H.txn b).lastWrite k = some v) : a = b := by
  by_contra hne
  exact hd a (mem_ids.mpr ha) b (mem_ids.mpr hb) hne k (Txn.writes_of_lastWrite hav)
    (hav.trans hbv.symm)

theorem mem_of_writer? (h : H.writer? k v = some t) : t ∈ H :=
  mem_ids.mp (List.mem_of_find?_eq_some h)

theorem lastWrite_of_writer? (h : H.writer? k v = some t) : (H.txn t).lastWrite k = some v := by
  simpa using List.find?_some h

/-- In a differentiated history, the resolution finds the only transaction that fits. -/
theorem writer?_eq_some_iff (hd : H.Differentiated) :
    H.writer? k v = some t ↔ t ∈ H ∧ (H.txn t).lastWrite k = some v := by
  refine ⟨fun h => ⟨mem_of_writer? h, lastWrite_of_writer? h⟩, fun ⟨ht, hv⟩ => ?_⟩
  cases hw : H.writer? k v with
  | none =>
    have := List.find?_eq_none.mp hw t (mem_ids.mpr ht)
    simp [hv] at this
  | some t' =>
    rw [hd.eq (mem_of_writer? hw) ht (lastWrite_of_writer? hw) hv]

/-! ### The abstract history has its support in the identifiers of the history -/

@[simp] theorem toAbs_so : H.toAbs.so = H.so := rfl

@[simp] theorem toAbs_writeKeys (t : TxnId) : H.toAbs.writeKeys t = (H.txn t).writeKeys := rfl

theorem toAbs_reads (t : TxnId) :
    H.toAbs.reads t = (H.txn t).extReads.filterMap H.resolve := rfl

theorem toAbs_writes_iff : H.toAbs.Writes t k ↔ (H.txn t).Writes k := Iff.rfl

theorem toAbs_reads_of_notMem (h : t ∉ H) : H.toAbs.reads t = [] := by
  simp [toAbs_reads, txn_of_notMem h]

theorem toAbs_writeKeys_of_notMem (h : t ∉ H) : H.toAbs.writeKeys t = [] := by
  simp [txn_of_notMem h]

theorem mem_toAbs_reads {w : TxnId} :
    (k, w) ∈ H.toAbs.reads t ↔ ∃ v, (k, v) ∈ (H.txn t).extReads ∧ H.writer? k v = some w := by
  simp only [toAbs_reads, List.mem_filterMap, resolve, Option.map_eq_some_iff, Prod.mk.injEq,
    Prod.exists]
  constructor
  · rintro ⟨k', v, hmem, w', hw, rfl, rfl⟩
    exact ⟨v, hmem, hw⟩
  · rintro ⟨v, hmem, hw⟩
    exact ⟨k, v, hmem, w, hw, rfl, rfl⟩

/-- The writer of a read writes the key. -/
theorem toAbs_writes_of_wrK {t₁ t₃ : TxnId} (h : H.toAbs.wrK k t₁ t₃) :
    H.toAbs.Writes t₁ k := by
  obtain ⟨v, -, hw⟩ := mem_toAbs_reads.mp h
  exact toAbs_writes_iff.mpr (Txn.writes_of_lastWrite (lastWrite_of_writer? hw))

/-- The writer of a read in the abstract history is in the history. -/
theorem writer_mem_of_mem_reads {w : TxnId} (h : (k, w) ∈ H.toAbs.reads t) : w ∈ H := by
  obtain ⟨v, -, hw⟩ := mem_toAbs_reads.mp h
  exact mem_of_writer? hw

/-- A transaction with a read in the abstract history is in the history. -/
theorem mem_of_mem_reads {x : κ × TxnId} (h : x ∈ H.toAbs.reads t) : t ∈ H := by
  by_contra hn
  rw [toAbs_reads_of_notMem hn] at h
  exact absurd h List.not_mem_nil

/-- A transaction that writes a key is in the history. -/
theorem mem_of_toAbs_writes (h : H.toAbs.Writes t k) : t ∈ H := by
  by_contra hn
  have h' : k ∈ H.toAbs.writeKeys t := h
  rw [toAbs_writeKeys_of_notMem hn] at h'
  exact absurd h' List.not_mem_nil

/-! ### Monotonicity -/

/--
The abstract history of a prefix is a sub-history. The larger history must be differentiated:
then a later transaction cannot change the writer of an earlier read.
-/
theorem toAbs_mono (h : H₁ ≤ H₂) (hd : H₂.Differentiated) : H₁.toAbs ≤ H₂.toAbs := by
  refine ⟨fun a b hab => so_of_le h hab, fun t => ?_, fun t => ?_⟩
  · by_cases ht : t ∈ H₁
    · simp [txn_of_le h ht]
    · simp [txn_of_notMem ht]
  · by_cases ht : t ∈ H₁
    · rw [toAbs_reads, toAbs_reads, txn_of_le h ht]
      refine List.filterMap_sublist_of_imp (fun kv x hx => ?_) _
      simp only [resolve, Option.map_eq_some_iff] at hx ⊢
      obtain ⟨w, hw, rfl⟩ := hx
      refine ⟨w, (writer?_eq_some_iff hd).mpr ⟨mem_of_le h (mem_of_writer? hw), ?_⟩, rfl⟩
      rw [txn_of_le h (mem_of_writer? hw)]
      exact lastWrite_of_writer? hw
    · rw [toAbs_reads_of_notMem ht]
      exact List.nil_sublist _

omit [DecidableEq ν] in
/-- A prefix of a differentiated history is differentiated. -/
theorem Differentiated.of_le (h : H₁ ≤ H₂) (hd : H₂.Differentiated) : H₁.Differentiated := by
  intro a ha b hb hne k hk
  rw [mem_ids] at ha hb
  rw [← txn_of_le h ha, ← txn_of_le h hb]
  refine hd a (mem_ids.mpr (mem_of_le h ha)) b (mem_ids.mpr (mem_of_le h hb)) hne k ?_
  rw [txn_of_le h ha]
  exact hk

/-- A prefix of an internally consistent history is internally consistent. -/
theorem IntConsistent.of_le (h : H₁ ≤ H₂) (hc : H₂.IntConsistent) : H₁.IntConsistent := by
  intro t ht
  rw [mem_ids] at ht
  rw [← txn_of_le h ht]
  exact hc t (mem_ids.mpr (mem_of_le h ht))

omit [DecidableEq ν] in
/-- A history is differentiated if and only if two transactions with the same last write of a key
are equal. -/
theorem differentiated_iff : H.Differentiated ↔
    ∀ a ∈ H, ∀ b ∈ H, ∀ k v, (H.txn a).lastWrite k = some v → (H.txn b).lastWrite k = some v →
      a = b := by
  classical
  constructor
  · intro h a ha b hb k v hav hbv
    exact h.eq ha hb hav hbv
  · intro h a ha b hb hne k hk heq
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hk)
    exact hne (h a (mem_ids.mp ha) b (mem_ids.mp hb) k v hv (heq ▸ hv))

omit [DecidableEq ν] in
/-- A value has no writer if and only if it is not the last write of the key in any
transaction. -/
theorem writer?_eq_none_iff [DecidableEq ν] {k : κ} {v : ν} :
    H.writer? k v = none ↔ ∀ t ∈ H, (H.txn t).lastWrite k ≠ some v := by
  simp [writer?, List.find?_eq_none]

omit [DecidableEq ν] in
/-- In a differentiated history, each transaction that writes a key is the writer of a value. -/
theorem exists_writer_of_writes {t : TxnId} {k : κ} [DecidableEq ν] {H : History κ ν}
    (hd : H.Differentiated)
    (hk : (H.txn t).Writes k) : ∃ v, H.writer? k v = some t := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hk)
  exact ⟨v, (writer?_eq_some_iff hd).mpr ⟨mem_of_toAbs_writes hk, hv⟩⟩

/-- In a history in which each external read has a writer, the abstract reads of a transaction
have the same number as its external reads. -/
theorem length_reads (hr : H.ReadsResolved) (t : TxnId) :
    (H.toAbs.reads t).length = (H.txn t).extReads.length := by
  by_cases ht : t ∈ H
  · rw [toAbs_reads, List.length_filterMap_eq_countP, List.countP_eq_length]
    intro kv hkv
    simpa [resolve] using hr t (mem_ids.mpr ht) kv hkv
  · simp [toAbs_reads_of_notMem ht, txn_of_notMem ht]

end History

end IsolationMonitoring
