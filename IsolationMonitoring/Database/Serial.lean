module

public import IsolationMonitoring.Database.Store
public import IsolationMonitoring.Isolation.Finite

/-!
# Serial execution and serializability

A history is operationally serializable if a serial database can make it: the transactions run
one after the other, in an order that agrees with the session order, and each read returns the
value that the store has at that time.

## Main definitions

* `execAll σ L`: run the transactions `L` one after the other on the store `σ`.
* `applyAll σ L`: the store `σ` after the last writes of the transactions `L`.
* `History.SerialOrder H p`: the list `p` is a serial schedule of `H`.
* `History.Serializable H`: `H` has a serial schedule.

## Main statements

* `execAll_map_isSome_iff`: a serial execution is possible if and only if each transaction is
  internally consistent and each external read returns the value of the store before the
  transaction.
* `eq_applyAll_of_execAll`: the result of a serial execution is the store after the last writes.
* `applyAll_eq_or`: the value of a key after some transactions is the last write, or the value
  before them.
* `History.serialOrder_iff`: the relation between a serial schedule `p` of a differentiated history
  and the condition `SatWith .ser` for the position order of `p`.
* `History.serializable_iff`: **adequacy of the axiom of Serializability.** A differentiated
  history is operationally serializable if and only if it is well-formed and satisfies the level
  `ser`.
-/

@[expose] public section

namespace IsolationMonitoring

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]

/-- Run the transactions one after the other. -/
def execAll (σ : Store κ ν) : List (Txn κ ν) → Option (Store κ ν)
  | [] => some σ
  | T :: L => (T.exec σ).bind fun σ' => execAll σ' L

omit [DecidableEq ν] in
/-- The store after the last writes of the transactions. -/
def applyAll (σ : Store κ ν) (L : List (Txn κ ν)) : Store κ ν :=
  L.foldl (fun σ T => T.apply σ) σ

theorem execAll_cons_isSome (σ : Store κ ν) (T : Txn κ ν) (L : List (Txn κ ν)) :
    (execAll σ (T :: L)).isSome ↔
      T.IntConsistent ∧ (∀ kv ∈ T.extReads, σ kv.1 = some kv.2) ∧
        (execAll (T.apply σ) L).isSome := by
  constructor
  · intro h
    cases he : T.exec σ with
    | none => simp [execAll, he] at h
    | some σ' =>
      obtain ⟨h₁, h₂, rfl⟩ := Txn.exec_eq_some_iff.mp he
      simp only [execAll, he, Option.bind_some] at h
      exact ⟨h₁, h₂, h⟩
  · rintro ⟨h₁, h₂, h₃⟩
    have he : T.exec σ = some (T.apply σ) := Txn.exec_eq_some_iff.mpr ⟨h₁, h₂, rfl⟩
    simp only [execAll, he, Option.bind_some]
    exact h₃

/--
A serial execution is possible if and only if each transaction is internally consistent and
each external read returns the value of the store before the transaction.
-/
theorem execAll_map_isSome_iff {ι : Type*} (f : ι → Txn κ ν) (σ : Store κ ν) (p : List ι) :
    (execAll σ (p.map f)).isSome ↔ ∀ p₁ t p₂, p = p₁ ++ t :: p₂ →
      (f t).IntConsistent ∧ ∀ kv ∈ (f t).extReads, applyAll σ (p₁.map f) kv.1 = some kv.2 := by
  induction p generalizing σ with
  | nil => simp [execAll]
  | cons t p ih =>
    rw [List.map_cons, execAll_cons_isSome, ih]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩ p₁ t' p₂ hsplit
      cases p₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hsplit
        obtain ⟨rfl, rfl⟩ := hsplit
        exact ⟨h₁, h₂⟩
      | cons u p₁ =>
        simp only [List.cons_append, List.cons.injEq] at hsplit
        obtain ⟨rfl, rfl⟩ := hsplit
        exact h₃ p₁ t' p₂ rfl
    · intro h
      refine ⟨(h [] t p rfl).1, (h [] t p rfl).2, fun p₁ t' p₂ hsplit => ?_⟩
      subst hsplit
      exact h (t :: p₁) t' p₂ rfl

omit [DecidableEq ν] in
theorem applyAll_append (σ : Store κ ν) (L₁ L₂ : List (Txn κ ν)) :
    applyAll σ (L₁ ++ L₂) = applyAll (applyAll σ L₁) L₂ := List.foldl_append

omit [DecidableEq ν] in
/-- The value of a key after some transactions is the last write, or the value before. -/
theorem applyAll_eq_or (σ : Store κ ν) (L : List (Txn κ ν)) (k : κ) :
    applyAll σ L k = (applyAll Store.empty L k).or (σ k) := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L T ih =>
    rw [applyAll_append, applyAll_append]
    change (T.lastWrite k).or (applyAll σ L k) =
      ((T.lastWrite k).or (applyAll Store.empty L k)).or (σ k)
    rw [ih, Option.or_assoc]

/-- The result of a serial execution is the store after the last writes. -/
theorem eq_applyAll_of_execAll {σ σ' : Store κ ν} {L : List (Txn κ ν)}
    (h : execAll σ L = some σ') : σ' = applyAll σ L := by
  induction L generalizing σ with
  | nil => exact (Option.some.inj h).symm
  | cons T L ih =>
    rw [execAll, Option.bind_eq_some_iff] at h
    obtain ⟨σ₁, h₁, h₂⟩ := h
    rw [ih h₂, Txn.exec_eq_apply h₁]
    rfl

omit [DecidableEq ν] in
/-- Transactions that do not write `k` do not change the value of `k`. -/
theorem applyAll_of_not_writes (σ : Store κ ν) (L : List (Txn κ ν)) (k : κ)
    (h : ∀ T ∈ L, ¬ T.Writes k) : applyAll σ L k = σ k := by
  induction L generalizing σ with
  | nil => rfl
  | cons T L ih =>
    have hT : T.lastWrite k = none := Txn.lastWrite_eq_none.mpr (h T List.mem_cons_self)
    rw [show applyAll σ (T :: L) = applyAll (T.apply σ) L from rfl,
      ih _ fun T' hT' => h T' (List.mem_cons_of_mem _ hT')]
    simp [Txn.apply, hT]

omit [DecidableEq ν] in
/-- The value of `k` is the last write of the last transaction that writes `k`. -/
theorem applyAll_of_split (σ : Store κ ν) {L₁ L₂ : List (Txn κ ν)} {T : Txn κ ν} {k : κ} {v : ν}
    (hT : T.lastWrite k = some v) (h : ∀ T' ∈ L₂, ¬ T'.Writes k) :
    applyAll σ (L₁ ++ T :: L₂) k = some v := by
  rw [applyAll_append,
    show applyAll (applyAll σ L₁) (T :: L₂) = applyAll (T.apply (applyAll σ L₁)) L₂ from rfl,
    applyAll_of_not_writes _ _ _ h]
  simp [Txn.apply, hT]

omit [DecidableEq ν] in
/-- A value in the store comes from the last transaction that writes the key. -/
theorem exists_split_of_applyAll {ι : Type*} (f : ι → Txn κ ν) (p : List ι) {k : κ} {v : ν}
    (h : applyAll Store.empty (p.map f) k = some v) :
    ∃ p₁ t p₂, p = p₁ ++ t :: p₂ ∧ (f t).lastWrite k = some v ∧
      ∀ t' ∈ p₂, ¬ (f t').Writes k := by
  induction p using List.reverseRecOn with
  | nil => simp [applyAll, Store.empty] at h
  | append_singleton p t ih =>
    rw [List.map_append, applyAll_append] at h
    change ((f t).lastWrite k).or (applyAll Store.empty (p.map f) k) = some v at h
    cases hl : (f t).lastWrite k with
    | some v' =>
      rw [hl, Option.some_or] at h
      exact ⟨p, t, [], rfl, hl.trans h, by simp⟩
    | none =>
      rw [hl, Option.none_or] at h
      obtain ⟨p₁, t₁, p₂, rfl, h₁, h₂⟩ := ih h
      refine ⟨p₁, t₁, p₂ ++ [t], by simp, h₁, fun t' ht' => ?_⟩
      rcases List.mem_append.mp ht' with ht' | ht'
      · exact h₂ t' ht'
      · rw [List.mem_singleton] at ht'
        subst ht'
        exact Txn.lastWrite_eq_none.mp hl

namespace History

variable {H : History κ ν} {p : List TxnId}

/--
The list `p` is a serial schedule of `H`: it contains each transaction one time, it agrees with
the session order, and the serial execution from the empty store is possible.
-/
def SerialOrder (H : History κ ν) (p : List TxnId) : Prop :=
  p.Perm H.ids ∧ (∀ a b, H.so a b → ltOf p a b) ∧
    (execAll Store.empty (p.map H.txn)).isSome

/-- The history has a serial schedule. -/
def Serializable (H : History κ ν) : Prop := ∃ p, H.SerialOrder p

/--
Let `p` be a permutation of the identifiers of a differentiated history `H`. Then `p` is a serial
schedule if and only if `H` is well-formed and `SatWith .ser H.toAbs (ltOf p)` holds.
-/
theorem serialOrder_iff (hd : H.Differentiated) (hp : p.Perm H.ids) :
    ((∀ a b, H.so a b → ltOf p a b) ∧ (execAll Store.empty (p.map H.txn)).isSome) ↔
      H.WellFormed ∧ SatWith .ser H.toAbs (ltOf p) := by
  have hnd : p.Nodup := hp.nodup_iff.mpr (nodup_ids H)
  have hmem : ∀ {t}, t ∈ p ↔ t ∈ H := fun {t} => hp.mem_iff.trans mem_ids
  rw [execAll_map_isSome_iff]
  constructor
  · rintro ⟨hso, hex⟩
    have key : ∀ p₁ t₃ p₂, p = p₁ ++ t₃ :: p₂ → ∀ k v, (k, v) ∈ (H.txn t₃).extReads →
        ∃ q₁ t₁ q₂, p₁ = q₁ ++ t₁ :: q₂ ∧ H.writer? k v = some t₁ ∧
          ∀ t' ∈ q₂, ¬ (H.txn t').Writes k := by
      intro p₁ t₃ p₂ hsplit k v hkv
      obtain ⟨q₁, t₁, q₂, rfl, hlw, hno⟩ :=
        exists_split_of_applyAll H.txn p₁ ((hex p₁ t₃ p₂ hsplit).2 (k, v) hkv)
      refine ⟨q₁, t₁, q₂, rfl, (writer?_eq_some_iff hd).mpr ⟨hmem.mp ?_, hlw⟩, hno⟩
      rw [hsplit]
      simp
    refine ⟨⟨fun t ht => ?_, fun t ht kv hkv => ?_⟩, fun a b hab => ?_,
      fun t₃ j k t₁ t₂ hr hne hw hpre => ?_⟩
    · obtain ⟨p₁, p₂, hsplit⟩ := List.append_of_mem (hp.mem_iff.mpr ht)
      exact (hex p₁ t p₂ hsplit).1
    · obtain ⟨p₁, p₂, hsplit⟩ := List.append_of_mem (hp.mem_iff.mpr ht)
      obtain ⟨q₁, t₁, q₂, -, hw, -⟩ := key p₁ t p₂ hsplit kv.1 kv.2 hkv
      simp [hw]
    · rcases hab with hab | hab
      · exact hso a b hab
      · obtain ⟨k, hk⟩ := AbsHistory.wr_iff.mp hab
        obtain ⟨v, hkv, hw⟩ := mem_toAbs_reads.mp hk
        obtain ⟨p₁, p₂, hsplit⟩ := List.append_of_mem (hmem.mpr (mem_of_mem_reads hk))
        obtain ⟨q₁, t₁, q₂, hq, hw', -⟩ := key p₁ b p₂ hsplit k v hkv
        have ht₁ : t₁ = a := Option.some.inj (hw'.symm.trans hw)
        subst ht₁ hsplit
        exact (ltOf_append_cons_left (notMem_left_of_nodup hnd)).mpr (by rw [hq]; simp)
    · have hmem₁ : (k, t₁) ∈ H.toAbs.reads t₃ := List.mem_of_getElem? hr
      obtain ⟨v, hkv, hw₁⟩ := mem_toAbs_reads.mp hmem₁
      obtain ⟨p₁, p₂, hsplit⟩ := List.append_of_mem (hmem.mpr (mem_of_mem_reads hmem₁))
      obtain ⟨q₁, t₁', q₂, hq, hw', hno⟩ := key p₁ t₃ p₂ hsplit k v hkv
      have ht₁ : t₁' = t₁ := Option.some.inj (hw'.symm.trans hw₁)
      subst ht₁ hsplit
      have h₂ : t₂ ∈ p₁ := (ltOf_append_cons_left (notMem_left_of_nodup hnd)).mp hpre
      subst hq
      have e : (q₁ ++ t₁' :: q₂) ++ t₃ :: p₂ = q₁ ++ t₁' :: (q₂ ++ t₃ :: p₂) := by simp
      rcases List.mem_append.mp h₂ with h₂ | h₂
      · rw [e] at hnd ⊢
        exact (ltOf_append_cons_left (notMem_left_of_nodup hnd)).mpr h₂
      · rcases List.mem_cons.mp h₂ with h₂ | h₂
        · exact absurd h₂ hne
        · exact absurd hw (hno t₂ h₂)
  · rintro ⟨⟨hic, hrr⟩, hrel, hax⟩
    refine ⟨fun a b hab => hrel a b (Or.inl hab), fun p₁ t₃ p₂ hsplit => ?_⟩
    have ht₃ : t₃ ∈ H := hmem.mp (by rw [hsplit]; simp)
    refine ⟨hic t₃ (mem_ids.mpr ht₃), fun kv hkv => ?_⟩
    obtain ⟨k, v⟩ := kv
    obtain ⟨t₁, hw₁⟩ := Option.isSome_iff_exists.mp (hrr t₃ (mem_ids.mpr ht₃) (k, v) hkv)
    have hmem₁ : (k, t₁) ∈ H.toAbs.reads t₃ := mem_toAbs_reads.mpr ⟨v, hkv, hw₁⟩
    have hlt : ltOf p t₁ t₃ := hrel t₁ t₃ (Or.inr (AbsHistory.wrK.wr hmem₁))
    subst hsplit
    have h₁ : t₁ ∈ p₁ := (ltOf_append_cons_left (notMem_left_of_nodup hnd)).mp hlt
    obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem h₁
    rw [List.map_append, List.map_cons]
    refine applyAll_of_split _ (lastWrite_of_writer? hw₁) fun T' hT' hwT' => ?_
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hT'
    have e : (q₁ ++ t₁ :: q₂) ++ t₃ :: p₂ = q₁ ++ t₁ :: (q₂ ++ t₃ :: p₂) := by simp
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hmem₁
    have hlt₃ : ltOf ((q₁ ++ t₁ :: q₂) ++ t₃ :: p₂) t' t₃ :=
      (ltOf_append_cons_left (notMem_left_of_nodup hnd)).mpr (by simp [ht'])
    have hgt : ltOf ((q₁ ++ t₁ :: q₂) ++ t₃ :: p₂) t₁ t' := by
      rw [e] at hnd ⊢
      exact (ltOf_append_cons_right hnd).mpr (by simp [ht'])
    have hne : t' ≠ t₁ := fun e' => ltOf_irrefl _ t₁ (e' ▸ hgt)
    exact ltOf_asymm hgt (hax t₃ j k t₁ t' hj hne hwT' hlt₃)

/--
**Adequacy of the axiom of Serializability.** A differentiated history is operationally
serializable if and only if it is well-formed and satisfies the level `ser`.
-/
theorem serializable_iff (hd : H.Differentiated) : H.Serializable ↔ H.Consistent .ser := by
  rw [Consistent, sat_iff_exists_perm]
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨hwf, hs⟩ := (serialOrder_iff hd hp).mp h
    exact ⟨hwf, p, hp, hs⟩
  · rintro ⟨hwf, p, hp, hs⟩
    exact ⟨p, hp, (serialOrder_iff hd hp).mpr ⟨hwf, hs⟩⟩

end History

end IsolationMonitoring
