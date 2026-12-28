module

public import IsolationMonitoring.Isolation.Saturation
public import IsolationMonitoring.Monitoring.Trace
public import Mathlib.Data.Set.Card

/-!
# The arrival order of the transactions

A theorem about an explicit input often speaks about the index of an arrival in the list. The
definitions of the framework speak about the identifiers of the transactions. This file connects
the two.

## Main definitions

* `Incremental.arrivalIds l`: the identifiers of the transactions in arrival order. This is
  `History.idsFrom` for the empty history.
* `Incremental.arrivalPos l t`: the arrival position of the transaction `t`. The first arrival has
  the position 0.
* `Incremental.arrivalId l i`: the identifier of the transaction with the arrival position `i`.

## Main statements

* `Incremental.arrivalIds_concat`: the arrival order after one more arrival.
* `Incremental.arrivalIds_perm`: `arrivalIds l` contains each transaction of the history one time.
* `Incremental.map_txn_arrivalIds`: the transactions of `arrivalIds l` are the transactions of the
  arrivals, in the same order.
* `Incremental.arrivalId_arrivalPos`, `Incremental.arrivalPos_arrivalId`: `arrivalId l` and
  `arrivalPos l` are inverse on the transactions of the history and the positions of the list.
* `Incremental.ltOf_arrivalIds_of_so`: the arrival order contains the session order.
* `Incremental.so_arrivalId_iff`, `Incremental.wr_arrivalId_iff`, `Incremental.wrK_arrivalId_iff`,
  `Incremental.writes_arrivalId_iff`: the session order, the write-read relation, its part for one
  key, and the writes, as conditions on the arrivals of the list. The two statements about the
  write-read relation are for a differentiated history.
* `Incremental.writerFirst_iff_getElem?`: the predicate `Admissible.writerFirst` as a condition on
  the indices of the list.
* `Incremental.ncard_pairs_eq`: if a relation contains only transactions of the history, its number
  of pairs is the number of the related pairs of arrival positions.
* `Incremental.rel_forward`, `Incremental.transGen_rel_forward`: in a writer-first input, each edge
  and each path of `so ∪ wr` goes from an earlier arrival to a later arrival.
* `Incremental.sat_of_forward`: let `I ≤ cc`. If each saturation edge goes to a later arrival, the
  history satisfies `I`.
* `Incremental.sat_ser_of_rank`: a sufficient condition for Serializability with a rank function on
  the transactions.
-/

@[expose] public section

namespace IsolationMonitoring.Incremental

open History Relation

variable {κ ν : Type}

/-! ### Definitions -/

/-- The identifiers of the transactions in arrival order. -/
def arrivalIds (l : List (Arrival κ ν)) : List TxnId := idsFrom ∅ l

/-- The arrival position of a transaction. If `t` is not in the history of `l`, the value is the
length of `l`. -/
def arrivalPos (l : List (Arrival κ ν)) (t : TxnId) : ℕ := (arrivalIds l).idxOf t

/-- The identifier of the transaction with the arrival position `i`. If `i` is not a position of
`l`, the value is the default `⟨0, 0⟩`, and it has no meaning. -/
def arrivalId (l : List (Arrival κ ν)) (i : ℕ) : TxnId := (arrivalIds l).getD i ⟨0, 0⟩

/-! ### Identifiers, positions, and the session order -/

section Order

variable {l : List (Arrival κ ν)} {a b : Arrival κ ν} {t u v : TxnId} {i j : ℕ}

theorem arrivalIds_concat (l : List (Arrival κ ν)) (a : Arrival κ ν) :
    arrivalIds (l ++ [a]) = arrivalIds l ++ [(ofTrace l).nextId a.sid] :=
  idsFrom_append ∅ l [a]

theorem mem_arrivalIds : t ∈ arrivalIds l ↔ t ∈ ofTrace l := by
  rw [ofTrace, mem_foldl_add]
  simp [arrivalIds]

theorem nodup_arrivalIds (l : List (Arrival κ ν)) : (arrivalIds l).Nodup := nodup_idsFrom ∅ l

/-- The arrival order contains each transaction of the history one time. -/
theorem arrivalIds_perm (l : List (Arrival κ ν)) : (arrivalIds l).Perm (ofTrace l).ids :=
  (List.perm_ext_iff_of_nodup (nodup_arrivalIds l) (nodup_ids _)).mpr fun _ =>
    mem_arrivalIds.trans mem_ids.symm

/-- The transactions of the arrival order are the transactions of the input. -/
theorem map_txn_arrivalIds (l : List (Arrival κ ν)) :
    (arrivalIds l).map (ofTrace l).txn = l.map Arrival.txn := map_txn_idsFrom ∅ l

/-- The arrival order contains the session order. -/
theorem ltOf_arrivalIds_of_so (h : (ofTrace l).so u v) : ltOf (arrivalIds l) u v :=
  (so_idsFrom ∅ l h (mem_arrivalIds.mpr h.mem_right)).resolve_left (notMem_empty u)

theorem length_arrivalIds (l : List (Arrival κ ν)) : (arrivalIds l).length = l.length := by
  simpa [arrivalIds] using congrArg List.length (map_sid_idsFrom ∅ l)

theorem arrivalPos_lt (h : t ∈ ofTrace l) : arrivalPos l t < l.length := by
  rw [← length_arrivalIds]
  exact List.idxOf_lt_length_of_mem (mem_arrivalIds.mpr h)

theorem getElem?_arrivalIds (hi : i < l.length) : (arrivalIds l)[i]? = some (arrivalId l i) := by
  have h : i < (arrivalIds l).length := by rwa [length_arrivalIds]
  simp [arrivalId, List.getElem?_eq_getElem h]

theorem arrivalId_mem (hi : i < l.length) : arrivalId l i ∈ ofTrace l :=
  mem_arrivalIds.mp (List.mem_of_getElem? (getElem?_arrivalIds hi))

theorem arrivalId_arrivalPos (h : t ∈ ofTrace l) : arrivalId l (arrivalPos l t) = t := by
  have h₁ := getElem?_arrivalIds (arrivalPos_lt h)
  rw [arrivalPos, List.getElem?_idxOf (mem_arrivalIds.mpr h)] at h₁
  exact (Option.some.inj h₁).symm

theorem arrivalPos_arrivalId (hi : i < l.length) : arrivalPos l (arrivalId l i) = i := by
  have h : i < (arrivalIds l).length := by rwa [length_arrivalIds]
  have h₁ : arrivalId l i = (arrivalIds l)[i] := by simp [arrivalId, List.getElem?_eq_getElem h]
  rw [arrivalPos, h₁]
  exact (nodup_arrivalIds l).idxOf_getElem i h

theorem arrivalId_inj (hi : i < l.length) (hj : j < l.length) :
    arrivalId l i = arrivalId l j ↔ i = j := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rw [← arrivalPos_arrivalId hi, h, arrivalPos_arrivalId hj]

/-- Two transactions of the history with the same arrival position are equal. -/
theorem arrivalPos_inj (hu : u ∈ ofTrace l) (hv : v ∈ ofTrace l) :
    arrivalPos l u = arrivalPos l v ↔ u = v := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rw [← arrivalId_arrivalPos hu, h, arrivalId_arrivalPos hv]

/-- Each transaction of the history has an arrival position. -/
theorem exists_arrivalId (h : t ∈ ofTrace l) : ∃ i < l.length, t = arrivalId l i :=
  ⟨arrivalPos l t, arrivalPos_lt h, (arrivalId_arrivalPos h).symm⟩

theorem txn_arrivalId (h : l[i]? = some a) : (ofTrace l).txn (arrivalId l i) = a.txn := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  have h₁ := congrArg (·[i]?) (map_txn_arrivalIds l)
  simpa [getElem?_arrivalIds hi, h] using h₁

theorem sid_arrivalId (h : l[i]? = some a) : (arrivalId l i).sid = a.sid := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  have h₁ := congrArg (·[i]?) (map_sid_idsFrom ∅ l)
  change ((arrivalIds l).map TxnId.sid)[i]? = _ at h₁
  simpa [getElem?_arrivalIds hi, h] using h₁

/-- A session edge goes from an earlier arrival to a later arrival. -/
theorem so_forward (h : (ofTrace l).so u v) : arrivalPos l u < arrivalPos l v :=
  (ltOf_arrivalIds_of_so h).2.2

/-- The session order as a condition on the arrivals `a` and `b` with the indices `i` and `j`. -/
theorem so_arrivalId_iff (ha : l[i]? = some a) (hb : l[j]? = some b) :
    (ofTrace l).so (arrivalId l i) (arrivalId l j) ↔ i < j ∧ a.sid = b.sid := by
  have hi := (List.getElem?_eq_some_iff.mp ha).1
  have hj := (List.getElem?_eq_some_iff.mp hb).1
  rw [← sid_arrivalId ha, ← sid_arrivalId hb]
  constructor
  · intro h
    have h₁ := so_forward h
    rw [arrivalPos_arrivalId hi, arrivalPos_arrivalId hj] at h₁
    exact ⟨h₁, h.1⟩
  · rintro ⟨hlt, hs⟩
    rcases Nat.lt_trichotomy (arrivalId l i).idx (arrivalId l j).idx with h | h | h
    · exact ⟨hs, h, arrivalId_mem hj⟩
    · have := (arrivalId_inj hi hj).mp (congrArg₂ TxnId.mk hs h)
      omega
    · have h₁ := so_forward (l := l) ⟨hs.symm, h, arrivalId_mem hi⟩
      rw [arrivalPos_arrivalId hi, arrivalPos_arrivalId hj] at h₁
      omega

/-- Let the two ends of each pair of the relation `ρ` be transactions of the history. Then the
number of pairs of `ρ` is the number of pairs of arrival positions whose transactions are
related. -/
theorem ncard_pairs_eq {ρ : TxnId → TxnId → Prop}
    (h : ∀ u v, ρ u v → u ∈ ofTrace l ∧ v ∈ ofTrace l) :
    {e : TxnId × TxnId | ρ e.1 e.2}.ncard =
      {p : ℕ × ℕ | p.1 < l.length ∧ p.2 < l.length ∧
        ρ (arrivalId l p.1) (arrivalId l p.2)}.ncard := by
  have himg : {e : TxnId × TxnId | ρ e.1 e.2} =
      (fun p : ℕ × ℕ => (arrivalId l p.1, arrivalId l p.2)) ''
        {p : ℕ × ℕ | p.1 < l.length ∧ p.2 < l.length ∧
          ρ (arrivalId l p.1) (arrivalId l p.2)} := by
    ext ⟨u, v⟩
    constructor
    · intro huv
      obtain ⟨hu, hv⟩ := h u v huv
      obtain ⟨i, hi, rfl⟩ := exists_arrivalId hu
      obtain ⟨j, hj, rfl⟩ := exists_arrivalId hv
      exact ⟨(i, j), ⟨hi, hj, huv⟩, rfl⟩
    · rintro ⟨p, ⟨-, -, hp⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hp
  rw [himg]
  refine Set.InjOn.ncard_image ?_
  rintro ⟨i, j⟩ ⟨hi, hj, -⟩ ⟨i', j'⟩ ⟨hi', hj', -⟩ he
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  exact Prod.ext ((arrivalId_inj hi hi').mp h₁) ((arrivalId_inj hj hj').mp h₂)

end Order

/-! ### Reads and writes of the arrivals -/

section Values

variable [DecidableEq κ] [DecidableEq ν] {l : List (Arrival κ ν)} {a b : Arrival κ ν}
  {t u v : TxnId} {i j : ℕ} {k : κ} {x : ν} {I : Level}

theorem writes_arrivalId_iff (h : l[i]? = some a) :
    (ofTrace l).toAbs.Writes (arrivalId l i) k ↔ a.txn.Writes k := by
  rw [toAbs_writes_iff, txn_arrivalId h]

/-- Let the history be differentiated. If the last write of key `k` by an arrival has the value `x`,
its transaction is the writer of this value. -/
theorem writer?_arrivalId (hd : (ofTrace l).Differentiated) (h : l[i]? = some a)
    (hx : a.txn.lastWrite k = some x) : (ofTrace l).writer? k x = some (arrivalId l i) :=
  (writer?_eq_some_iff hd).mpr
    ⟨arrivalId_mem (List.getElem?_eq_some_iff.mp h).1, by rw [txn_arrivalId h, hx]⟩

/-- In a differentiated history, the reads of a key as a condition on the arrivals `a` and `b` with
the indices `i` and `j`. -/
theorem wrK_arrivalId_iff (hd : (ofTrace l).Differentiated) (ha : l[i]? = some a)
    (hb : l[j]? = some b) : (ofTrace l).toAbs.wrK k (arrivalId l i) (arrivalId l j) ↔
      ∃ x, (k, x) ∈ b.txn.extReads ∧ a.txn.lastWrite k = some x := by
  rw [AbsHistory.wrK, mem_toAbs_reads, txn_arrivalId hb]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [writer?_eq_some_iff hd, txn_arrivalId ha]
  exact and_iff_right (arrivalId_mem (List.getElem?_eq_some_iff.mp ha).1)

/-- In a differentiated history, the write-read relation as a condition on the arrivals `a` and `b`
with the indices `i` and `j`. -/
theorem wr_arrivalId_iff (hd : (ofTrace l).Differentiated) (ha : l[i]? = some a)
    (hb : l[j]? = some b) : (ofTrace l).toAbs.wr (arrivalId l i) (arrivalId l j) ↔
      ∃ kx ∈ b.txn.extReads, a.txn.lastWrite kx.1 = some kx.2 := by
  simp only [AbsHistory.wr_iff, wrK_arrivalId_iff hd ha hb, Prod.exists]

/-- The writer-first inputs as a condition on the indices of the list. -/
theorem writerFirst_iff_getElem? :
    Admissible.writerFirst l ↔
      (∀ (i j : ℕ) (a b : Arrival κ ν), i < j → l[i]? = some a → l[j]? = some b →
        ∀ k x, a.txn.lastWrite k = some x → b.txn.lastWrite k ≠ some x) ∧
      (∀ (i : ℕ) (a : Arrival κ ν), l[i]? = some a → a.txn.IntConsistent) ∧
      ∀ (j : ℕ) (b : Arrival κ ν), l[j]? = some b → ∀ kx ∈ b.txn.extReads,
        ∃ i < j, ∃ a, l[i]? = some a ∧ a.txn.lastWrite kx.1 = some kx.2 := by
  rw [Admissible.writerFirst_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [List.pairwise_iff_getElem]
    constructor
    · intro h i j a b hij ha hb
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
      exact h i j hi hj hij
    · intro h i j hi hj hij
      exact h i j _ _ hij (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
  · constructor
    · exact fun h i a ha => h a (List.mem_of_getElem? ha)
    · intro h a ha
      obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
      exact h i a hi
  · constructor
    · intro h j b hb kx hkx
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
      have hl : l = l.take j ++ l[j] :: l.drop (j + 1) := by simp
      obtain ⟨a, ha, hx⟩ := h _ _ _ hl kx hkx
      obtain ⟨i, hi, hia⟩ := List.mem_take_iff_getElem.mp ha
      exact ⟨i, by omega, a, List.getElem?_eq_some_iff.mpr ⟨by omega, hia⟩, hx⟩
    · rintro h l₁ b l₂ rfl kx hkx
      obtain ⟨i, hi, a, ha, hx⟩ := h l₁.length b (by simp) kx hkx
      rw [List.getElem?_append_left hi] at ha
      exact ⟨a, List.mem_of_getElem? ha, hx⟩

/-- In a writer-first input, a write-read edge goes from an earlier arrival to a later
arrival. -/
theorem wr_forward (hw : Admissible.writerFirst l) (h : (ofTrace l).toAbs.wr u v) :
    arrivalPos l u < arrivalPos l v := by
  obtain ⟨k, hk⟩ := AbsHistory.wr_iff.mp h
  obtain ⟨x, hx, hwr⟩ := mem_toAbs_reads.mp hk
  obtain ⟨j, hj, rfl⟩ := exists_arrivalId (mem_of_mem_reads hk)
  have hb := List.getElem?_eq_getElem hj
  rw [txn_arrivalId hb] at hx
  obtain ⟨i, hij, a, ha, hax⟩ := (writerFirst_iff_getElem?.mp hw).2.2 j _ hb _ hx
  rw [writer?_arrivalId hw.differentiated ha hax] at hwr
  rw [← Option.some.inj hwr, arrivalPos_arrivalId (by omega), arrivalPos_arrivalId hj]
  exact hij

/-- In a writer-first input, each edge of `so ∪ wr` goes from an earlier arrival to a later
arrival. -/
theorem rel_forward (hw : Admissible.writerFirst l) (h : (ofTrace l).toAbs.rel u v) :
    arrivalPos l u < arrivalPos l v :=
  h.elim so_forward (wr_forward hw)

/-- In a writer-first input, each path of `so ∪ wr` goes from an earlier arrival to a later
arrival. -/
theorem transGen_rel_forward (hw : Admissible.writerFirst l)
    (h : TransGen (ofTrace l).toAbs.rel u v) : arrivalPos l u < arrivalPos l v := by
  induction h with
  | single h => exact rel_forward hw h
  | tail _ h ih => exact ih.trans (rel_forward hw h)

/-- Let `I ≤ cc`. If each saturation edge goes from an earlier arrival to a later arrival, the
history satisfies `I`. -/
theorem sat_of_forward (hI : I ≤ .cc)
    (h : ∀ u v, (ofTrace l).toAbs.saturation I u v → arrivalPos l u < arrivalPos l v) :
    ofTrace l ⊨ I := by
  refine (sat_iff_acyclic hI).mpr
    (acyclic_of_le_strictOrder (s := ltOf (arrivalIds l)) fun u v huv => ?_)
  obtain ⟨hu, hv⟩ := mem_of_saturation huv
  exact ⟨mem_arrivalIds.mpr hu, mem_arrivalIds.mpr hv, h u v huv⟩

/--
**Serializability from a rank function.** Let the function `f` give different numbers to different
transactions of the history `H`. Let each edge of `so ∪ wr` go to a larger number. If `t₃` reads a
key `k` from `t₁`, a different writer of `k` must not have a number between the numbers of `t₁` and
`t₃`. Under these conditions, `H` satisfies Serializability.
-/
theorem sat_ser_of_rank {H : History κ ν} (f : TxnId → ℕ)
    (hinj : ∀ u ∈ H, ∀ v ∈ H, f u = f v → u = v) (hrel : ∀ u v, H.toAbs.rel u v → f u < f v)
    (hread : ∀ t₁ t₂ t₃ k, H.toAbs.wrK k t₁ t₃ → t₂ ≠ t₁ → H.toAbs.Writes t₂ k →
      f t₂ < f t₃ → f t₂ < f t₁) : H ⊨ .ser := by
  have hac : Acyclic fun u v => u ∈ H ∧ v ∈ H ∧ f u < f v :=
    acyclic_of_le_strictOrder (s := InvImage (· < ·) f) fun _ _ h => h.2.2
  obtain ⟨co, hco, hle⟩ := Acyclic.exists_strictTotalOrder hac
  refine ⟨co, hco, fun u v h => ?_, fun t₃ j k t₁ t₂ hr hne hw hp => ?_⟩
  · exact hle _ _ ⟨(mem_of_rel h).1, (mem_of_rel h).2, hrel u v h⟩
  · have hk : H.toAbs.wrK k t₁ t₃ := List.mem_of_getElem? hr
    have h₂ := mem_of_toAbs_writes hw
    have h₃ := mem_of_mem_reads hk
    refine hle _ _ ⟨h₂, writer_mem_of_mem_reads hk, hread t₁ t₂ t₃ k hk hne hw ?_⟩
    rcases Nat.lt_trichotomy (f t₂) (f t₃) with h | h | h
    · exact h
    · exact absurd (hinj _ h₂ _ h₃ h ▸ hp) (Std.Irrefl.irrefl (r := co) _)
    · exact absurd (IsTrans.trans _ _ _ hp (hle _ _ ⟨h₃, h₂, h⟩)) (Std.Irrefl.irrefl (r := co) _)

end Values

end IsolationMonitoring.Incremental
