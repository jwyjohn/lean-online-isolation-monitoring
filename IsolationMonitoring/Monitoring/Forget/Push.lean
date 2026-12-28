module

public import IsolationMonitoring.Monitoring.Forget.Insert
public import IsolationMonitoring.Monitoring.Trace

/-!
# One new arrival that keeps the isolation levels

An input `l` gets one new arrival `a`. This file gives three sufficient conditions that keep the
levels of the history. In each of the three statements, the new history is differentiated. The
shared file `Monitoring/Trace.lean` contains the conditions that keep the input assumptions.

## Main definitions

* `Forget.Unread l a`: no arrival of `l ++ [a]` has an external read that returns a last write of
  `a`.

## Main statements

* `Forget.sat_concat_reader`: a new session starts with a transaction that writes no key. Its
  external reads that have a writer read from one transaction only. This transaction keeps each
  level.
* `Forget.sat_concat_last`: no external read returns a last write of the new transaction. For each
  of its external reads, each different writer of the key is a session predecessor of the writer.
  This transaction keeps each level.
* `Forget.sat_concat_rc`: a transaction with no write and at most one external read keeps Read
  Committed.
-/

@[expose] public section

namespace IsolationMonitoring.Forget

open History

variable {κ ν : Type} [DecidableEq κ] {l : List (Arrival κ ν)} {a : Arrival κ ν}
  {t : TxnId} {k : κ} {v : ν} {I : Level}

variable [DecidableEq ν]

/-! ### The abstract history after one more arrival -/

omit [DecidableEq ν] in
/--
No arrival of `l ++ [a]` has an external read that returns a last write of `a`. An internal read
of `a` can return a value that `a` writes.
-/
def Unread (l : List (Arrival κ ν)) (a : Arrival κ ν) : Prop :=
  ∀ b ∈ l ++ [a], ∀ k v, (k, v) ∈ b.txn.extReads → a.txn.lastWrite k ≠ some v

omit [DecidableEq ν] in
/-- If the new transaction writes no key, no external read returns a last write of it. -/
theorem unread_of_not_writes (hw : ∀ k, ¬ a.txn.Writes k) : Unread l a :=
  fun _ _ k _ _ h => hw k (Txn.writes_of_lastWrite h)

/-- Let the new history be differentiated, and let no external read return a last write of `a`. Then
the abstract reads of the new transaction are its external reads that have a writer in `l`. -/
theorem mem_toAbs_reads_nextId (hd : (ofTrace (l ++ [a])).Differentiated) (hu : Unread l a) :
    (k, t) ∈ (ofTrace (l ++ [a])).toAbs.reads ((ofTrace l).nextId a.sid) ↔
      ∃ v, (k, v) ∈ a.txn.extReads ∧ (ofTrace l).writer? k v = some t := by
  rw [mem_toAbs_reads, txn_ofTrace_split l [] a]
  refine exists_congr fun v => and_congr_right fun hv => ?_
  rw [writer?_ofTrace_concat hd, ite_eq_right (hu a (by simp) k v hv)]

/-- Let the new history be differentiated, and let no external read return a last write of `a`. Then
the abstract history gets one new transaction, in the sense of `AddsOne`. -/
theorem addsOne_concat (hd : (ofTrace (l ++ [a])).Differentiated) (hu : Unread l a) :
    AddsOne (ofTrace l).toAbs (ofTrace (l ++ [a])).toAbs ((ofTrace l).nextId a.sid) := by
  have hread : ∀ t k v, (k, v) ∈ ((ofTrace (l ++ [a])).txn t).extReads →
      a.txn.lastWrite k ≠ some v := by
    intro t k v hkv
    by_cases ht : t ∈ ofTrace (l ++ [a])
    · obtain ⟨b, hb, -, e⟩ := exists_arrival_of_mem_ofTrace ht
      exact hu b hb k v (e ▸ hkv)
    · rw [txn_of_notMem ht] at hkv
      exact absurd hkv List.not_mem_nil
  have hpush : ofTrace (l ++ [a]) = (ofTrace l).push a.sid a.txn := ofTrace_concat l a
  have htxn : ∀ {t}, t ≠ (ofTrace l).nextId a.sid →
      (ofTrace (l ++ [a])).txn t = (ofTrace l).txn t := fun h => by rw [hpush, txn_push_of_ne h]
  refine ⟨fun hb hab => so_of_so_push hb (hpush ▸ hab), fun h => not_so_push_nextId (hpush ▸ h),
    fun ht hw => ?_, fun {t} ht => ?_, fun {t x} hx hxn => ?_⟩
  · rw [toAbs_writes_iff, htxn ht] at hw
    exact hw
  · rw [toAbs_reads, toAbs_reads, ← htxn ht]
    refine List.filterMap_congr rfl fun kv hkv => ?_
    rw [resolve, resolve, writer?_ofTrace_concat hd, ite_eq_right (hread t kv.1 kv.2 hkv)]
  · obtain ⟨k, w⟩ := x
    obtain ⟨v, hv, hw⟩ := mem_toAbs_reads.mp hx
    have hlw := lastWrite_of_writer? hw
    rw [show w = (ofTrace l).nextId a.sid from hxn, txn_ofTrace_split l [] a] at hlw
    exact hread t k v hv hlw

/-! ### The isolation levels -/

/--
**A new reader in a new session.** Let the history of `l` be differentiated. Let the arrival `a`
write no key, and let no arrival of `l` use its session. Let each external read of `a` that has a
writer read from `t`. Then the new history satisfies each level that the old history satisfies.
The proof puts `a` immediately after `t` in the commit order.
-/
theorem sat_concat_reader (hd : (ofTrace l).Differentiated) (hs : ∀ b ∈ l, b.sid ≠ a.sid)
    (hw : ∀ k, ¬ a.txn.Writes k)
    (ht : ∀ k v w, (k, v) ∈ a.txn.extReads → (ofTrace l).writer? k v = some w → w = t)
    (hI : ofTrace l ⊨ I) : ofTrace (l ++ [a]) ⊨ I := by
  have hd' := differentiated_concat_of_not_writes hd hw
  have hu : Unread l a := unread_of_not_writes hw
  have hreads : ∀ k w, (k, w) ∈ (ofTrace (l ++ [a])).toAbs.reads ((ofTrace l).nextId a.sid) →
      w = t := by
    intro k w h
    obtain ⟨v, hv, hw⟩ := (mem_toAbs_reads_nextId hd' hu).mp h
    exact ht k v w hv hw
  obtain ⟨co, hco⟩ := hI
  have := hco.strictTotal
  refine ⟨_, isCommitOrder_insertAt (D := fun b => b = t ∨ co b t) (addsOne_concat hd' hu) hco
    ?_ ?_ (Or.inl fun k h => ?_) ?_⟩
  · rintro b c hbc (rfl | hc)
    · exact Or.inr hbc
    · exact Or.inr (IsTrans.trans b c t hbc hc)
  · rintro b (hb | hb)
    · rw [toAbs_so, ofTrace_concat] at hb
      obtain ⟨hmem, hsid⟩ := so_push_nextId.mp hb
      obtain ⟨c, hc, hcb, -⟩ := exists_arrival_of_mem_ofTrace hmem
      exact absurd (hcb.trans hsid) (hs c hc)
    · obtain ⟨k, hk⟩ := AbsHistory.wr_iff.mp hb
      exact Or.inl (hreads k b hk)
  · rw [toAbs_writes_iff, txn_ofTrace_split l [] a] at h
    exact hw k h
  · intro j k t₁ t₂ hr hne _ _ hD _
    obtain rfl := hreads k t₁ (List.mem_of_getElem? hr)
    exact hD.resolve_left hne

/--
**A new last transaction.** Let the new history be differentiated, and let no external read return a
last write of the arrival `a`. For each external read of `a` from `t₁`, let each different writer
of the key in `l` be a session predecessor of `t₁`. Then the new history satisfies each level that
the old history satisfies. The proof puts `a` at the end of the commit order.
-/
theorem sat_concat_last (hd : (ofTrace (l ++ [a])).Differentiated) (hu : Unread l a)
    (hr : ∀ k v t₁ t₂, (k, v) ∈ a.txn.extReads → (ofTrace l).writer? k v = some t₁ → t₂ ≠ t₁ →
      ((ofTrace l).txn t₂).Writes k → (ofTrace l).so t₂ t₁) (hI : ofTrace l ⊨ I) :
    ofTrace (l ++ [a]) ⊨ I := by
  have hadd := addsOne_concat hd hu
  obtain ⟨co, hco⟩ := hI
  refine ⟨_, isCommitOrder_insertAt (D := fun _ => True) hadd hco
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) (Or.inr fun _ _ => trivial) ?_⟩
  intro j k t₁ t₂ hread hne h₂ hw _ _
  obtain ⟨v, hv, hw₁⟩ := (mem_toAbs_reads_nextId hd hu).mp (List.mem_of_getElem? hread)
  exact hco.rel_le _ _ (Or.inl (hr k v t₁ t₂ hv hw₁ hne (hadd.writes_of_ne h₂ hw)))

/--
**One external read is not a violation of Read Committed.** Let the history of `l` be
differentiated. Then a new transaction that writes no key and has at most one external read keeps
Read Committed. The session of the transaction can be old.
-/
theorem sat_concat_rc (hd : (ofTrace l).Differentiated) (hw : ∀ k, ¬ a.txn.Writes k)
    (hone : a.txn.extReads.length ≤ 1) (hI : ofTrace l ⊨ .rc) : ofTrace (l ++ [a]) ⊨ .rc := by
  have hd' := differentiated_concat_of_not_writes hd hw
  obtain ⟨co, hco⟩ := hI
  refine ⟨_, isCommitOrder_insertAt (D := fun _ => True)
    (addsOne_concat hd' (unread_of_not_writes hw)) hco
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) (Or.inr fun _ _ => trivial) ?_⟩
  rintro j k t₁ t₂ hr - - - - ⟨i, hij, -⟩
  have hj := (List.getElem?_eq_some_iff.mp hr).1
  have hle : ((ofTrace (l ++ [a])).toAbs.reads ((ofTrace l).nextId a.sid)).length ≤
      a.txn.extReads.length := by
    rw [toAbs_reads, txn_ofTrace_split l [] a]
    exact List.length_filterMap_le _ _
  omega

end IsolationMonitoring.Forget
