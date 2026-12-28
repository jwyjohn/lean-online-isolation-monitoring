module

public import IsolationMonitoring.Monitoring.Trace
public import IsolationMonitoring.Isolation.Saturation

/-!
# Writers of one key and the two continuations

One session writes different values to one key, one write for each transaction. A continuation
reads two of these values. The verdict tells which of the two values the session wrote first.

## Main definitions

* `OneKey`: the writer-first inputs with key 0 only and with the sessions 0 and 1 only.
* `OneKey.OneSession`: the writer-first inputs with key 0 only and with session 0 only.
* `OneKey.writes p`: session 0 writes the values of the list `p` to key 0, in the order of `p`.
* `OneKey.rcCont v v'`: one transaction of session 0 reads `v` and then `v'`.
* `OneKey.raCont v v' c`: a transaction of session 1 reads `v` and writes `c`. The next
  transaction of session 1 reads `v'`.

In a writer-first input, each writer arrives before its readers (`Admissible.writerFirst`).

## Main statements

The first four statements assume that `p` has no duplicate and contains `v` and `v'`. The relation
`ltOf p v v'` means that `v` is before `v'` in `p`.

* `OneKey.oneSession_rcCont`: the input `writes p ++ rcCont v v'` is in `OneKey.OneSession`.
* `OneKey.oneKey_raCont`: if `c` is not in `p`, the input `writes p ++ raCont v v' c` is in
  `OneKey`.
* `OneKey.sat_rcCont_iff`: if `v ≠ v'`, the input `writes p ++ rcCont v v'` satisfies RC if and
  only if `ltOf p v v'`.
* `OneKey.sat_raCont_iff`: if `c` is not in `p`, the input `writes p ++ raCont v v' c` satisfies
  a level from RA to SER if and only if `ltOf p v v'`.
* `OneKey.reads_of_single_read`: let the history of `writes p ++ w` be differentiated and let
  `x ∈ p`. A transaction whose only operation reads `x` from key 0 reads from `⟨0, p.idxOf x⟩`.
  The proof uses `writer?_eq`.
-/

@[expose] public section

namespace IsolationMonitoring

/-- The writer-first inputs with key 0 only and with the sessions 0 and 1 only. -/
def OneKey (l : List (Arrival ℕ ℕ)) : Prop :=
  Admissible.writerFirst l ∧ ∀ a ∈ l, a.sid < 2 ∧ ∀ o ∈ a.txn.ops, o.key = 0

/-- `OneKey l` is decidable. The test modules use this instance in `#guard`. -/
instance (l : List (Arrival ℕ ℕ)) : Decidable (OneKey l) :=
  inferInstanceAs (Decidable (_ ∧ _))

end IsolationMonitoring

namespace IsolationMonitoring.OneKey

open History

/-! ### The admissible inputs -/

/-- The writer-first inputs with key 0 only and with session 0 only. -/
def OneSession (l : List (Arrival ℕ ℕ)) : Prop :=
  Admissible.writerFirst l ∧ ∀ a ∈ l, a.sid = 0 ∧ ∀ o ∈ a.txn.ops, o.key = 0

/-- `OneSession l` is decidable. The test modules use this instance in `#guard`. -/
instance (l : List (Arrival ℕ ℕ)) : Decidable (OneSession l) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable {l l₁ l₂ : List (Arrival ℕ ℕ)}

/-- An input with session 0 only is an input with the sessions 0 and 1 only. -/
theorem OneSession.oneKey (h : OneSession l) : OneKey l :=
  ⟨h.1, fun a ha => ⟨by rw [(h.2 a ha).1]; decide, (h.2 a ha).2⟩⟩

/-- Each prefix of an input in `OneKey` is in `OneKey`. -/
theorem of_prefix (h : OneKey l₂) (hp : l₁ <+: l₂) : OneKey l₁ :=
  ⟨h.1.of_prefix hp, fun a ha => h.2 a (hp.subset ha)⟩

/-! ### The inputs -/

/-- The transaction that writes the value `v` to key 0. -/
def writeTxn (v : ℕ) : Txn ℕ ℕ := ⟨[.write 0 v]⟩

/-- Session 0 writes the values of `p` to key 0, one write for each transaction. -/
def writes (p : List ℕ) : List (Arrival ℕ ℕ) := p.map fun v => ⟨0, writeTxn v⟩

/-- The continuation for RC: one transaction of session 0 reads `v` and then `v'`. -/
def rcCont (v v' : ℕ) : List (Arrival ℕ ℕ) := [⟨0, ⟨[.read 0 v, .read 0 v']⟩⟩]

/--
The continuation for the levels from RA to SER. A transaction of session 1 reads `v` and writes
`c`. The next transaction of session 1 reads `v'`.
-/
def raCont (v v' c : ℕ) : List (Arrival ℕ ℕ) :=
  [⟨1, ⟨[.read 0 v, .write 0 c]⟩⟩, ⟨1, ⟨[.read 0 v']⟩⟩]

variable {p : List ℕ} {c v v' i j : ℕ} {w : List (Arrival ℕ ℕ)}

@[simp] theorem lastWrite_writeTxn : (writeTxn v).lastWrite 0 = some v := by
  simp [Txn.lastWrite, writeTxn, Txn.bufAux]

@[simp] theorem extReads_writeTxn : (writeTxn v).extReads = [] := rfl

@[simp] theorem writes_writeTxn : (writeTxn v).Writes 0 := by
  simp [Txn.Writes, Txn.writeKeys, writeTxn, Op.writeKey?]

theorem lastWrite_writeTxn_eq_some {k x : ℕ} (h : (writeTxn v).lastWrite k = some x) :
    k = 0 ∧ x = v := by
  have hk := Txn.writes_of_lastWrite h
  simp only [Txn.Writes, Txn.writeKeys, writeTxn, Op.writeKey?, List.filterMap_cons,
    List.filterMap_nil, List.mem_singleton] at hk
  subst hk
  rw [lastWrite_writeTxn] at h
  exact ⟨rfl, (Option.some.inj h).symm⟩

/-! ### The inputs are admissible -/

/-- If `p` has no duplicate, the input `writes p` is writer-first. -/
theorem writerFirst_writes (hp : p.Nodup) : Admissible.writerFirst (writes p) := by
  refine Admissible.writerFirst_of_extReads_eq_nil
    (differentiated_ofTrace_iff.mpr (List.pairwise_map.mpr (hp.imp ?_))) fun a ha => ?_
  · intro x y hxy k z hx hy
    exact hxy ((lastWrite_writeTxn_eq_some hx).2.symm.trans (lastWrite_writeTxn_eq_some hy).2)
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    exact ⟨rfl, rfl⟩

theorem oneSession_writes (hp : p.Nodup) : OneSession (writes p) := by
  refine ⟨writerFirst_writes hp, fun a ha => ?_⟩
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
  simp [writeTxn]

theorem exists_mem_writes (hv : v ∈ p) : ∃ b ∈ writes p, b.txn.lastWrite 0 = some v :=
  ⟨⟨0, writeTxn v⟩, List.mem_map.mpr ⟨v, hv, rfl⟩, lastWrite_writeTxn⟩

/--
Let `p` have no duplicate and contain `v` and `v'`. Then the input with the continuation for RC is
in `OneSession`. The values `v` and `v'` can be equal.
-/
theorem oneSession_rcCont (hp : p.Nodup) (hv : v ∈ p) (hv' : v' ∈ p) :
    OneSession (writes p ++ rcCont v v') := by
  have h₀ := writerFirst_writes hp
  refine ⟨Admissible.writerFirst_concat_iff.mpr ⟨h₀,
    differentiated_ofTrace_concat_iff.mpr ⟨h₀.differentiated, ?_⟩, rfl, ?_⟩, fun a ha => ?_⟩
  · intro b _ k x _ hx
    simp [Txn.lastWrite, Txn.bufAux] at hx
  · intro kv hkv
    have h : kv = (0, v) ∨ kv = (0, v') := by
      simpa [Txn.extReads, Txn.extReadsAux] using hkv
    rcases h with rfl | rfl
    · exact writer?_ofTrace_isSome_iff.mpr (exists_mem_writes hv)
    · exact writer?_ofTrace_isSome_iff.mpr (exists_mem_writes hv')
  · rcases List.mem_append.mp ha with ha | ha
    · exact (oneSession_writes hp).2 a ha
    · obtain rfl := List.mem_singleton.mp ha
      simp

/--
Let `p` have no duplicate and contain `v` and `v'`. Let the value `c` be new: `c` is not in `p`.
Then the input with the continuation for the levels from RA to SER is in `OneKey`. The values `v`
and `v'` can be equal.
-/
theorem oneKey_raCont (hp : p.Nodup) (hv : v ∈ p) (hv' : v' ∈ p) (hc : c ∉ p) :
    OneKey (writes p ++ raCont v v' c) := by
  have h₀ := writerFirst_writes hp
  have h₁ : Admissible.writerFirst
      (writes p ++ [(⟨1, ⟨[.read 0 v, .write 0 c]⟩⟩ : Arrival ℕ ℕ)]) := by
    refine Admissible.writerFirst_concat_iff.mpr ⟨h₀,
      differentiated_ofTrace_concat_iff.mpr ⟨h₀.differentiated, ?_⟩, ?_, ?_⟩
    · intro b hb k x hbx hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      obtain ⟨rfl, rfl⟩ := lastWrite_writeTxn_eq_some hbx
      have hcx : c = x := by simpa [Txn.lastWrite, Txn.bufAux] using hx
      exact hc (hcx ▸ hy)
    · simp [Txn.IntConsistent, Txn.intConsAux]
    · intro kv hkv
      obtain rfl : kv = (0, v) := by simpa [Txn.extReads, Txn.extReadsAux] using hkv
      exact writer?_ofTrace_isSome_iff.mpr (exists_mem_writes hv)
  have e : writes p ++ raCont v v' c =
      (writes p ++ [⟨1, ⟨[.read 0 v, .write 0 c]⟩⟩]) ++ [⟨1, ⟨[.read 0 v']⟩⟩] := by
    simp [raCont]
  refine ⟨?_, fun a ha => ?_⟩
  · rw [e]
    refine Admissible.writerFirst_concat_iff.mpr ⟨h₁,
      differentiated_ofTrace_concat_iff.mpr ⟨h₁.differentiated, ?_⟩, rfl, ?_⟩
    · intro b _ k x _ hx
      simp [Txn.lastWrite, Txn.bufAux] at hx
    · intro kv hkv
      obtain rfl : kv = (0, v') := by simpa [Txn.extReads, Txn.extReadsAux] using hkv
      obtain ⟨b, hb, hbv⟩ := exists_mem_writes hv'
      exact writer?_ofTrace_isSome_iff.mpr ⟨b, List.mem_append_left _ hb, hbv⟩
  · rcases List.mem_append.mp ha with ha | ha
    · exact (oneSession_writes hp).oneKey.2 a ha
    · simp only [raCont, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp

/-! ### The transactions and the writers of the history -/

theorem session_writes_append (s : ℕ) : (ofTrace (writes p ++ w)).session s =
    (if s = 0 then p.map writeTxn else []) ++ (w.filter fun a => a.sid = s).map Arrival.txn := by
  rw [session_ofTrace, List.filter_append, List.map_append]
  congr 1
  by_cases hs : s = 0
  · subst hs
    simp [writes, List.filter_map, Function.comp_def]
  · have hs' : ¬ 0 = s := fun e => hs e.symm
    simp [writes, List.filter_map, Function.comp_def, hs, hs']

/-- If `p` has a value with position `i`, then the identifier with position `i` in session 0 is in
the history. -/
theorem mem_writer (h : p[i]? = some v) : (⟨0, i⟩ : TxnId) ∈ ofTrace (writes p ++ w) := by
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp h
  rw [mem_def, session_writes_append]
  simp
  omega

/-- If `v` has position `i` in `p`, then the transaction with position `i` in session 0 is the
writer of `v`. -/
theorem txn_writer (h : p[i]? = some v) :
    (ofTrace (writes p ++ w)).txn ⟨0, i⟩ = writeTxn v := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  rw [txn, session_writes_append]
  simp [List.getD, List.getElem?_append_left, hi, he]

/-- Let the history be differentiated, and let `v` have position `i` in `p`. Then the resolution
finds the transaction with position `i` in session 0 as the writer of `v`. -/
theorem writer?_eq (hd : (ofTrace (writes p ++ w)).Differentiated) (h : p[i]? = some v) :
    (ofTrace (writes p ++ w)).writer? 0 v = some ⟨0, i⟩ :=
  (writer?_eq_some_iff hd).mpr ⟨mem_writer h, by rw [txn_writer h, lastWrite_writeTxn]⟩

/-! ### Read Committed -/

/--
The reads of the transaction of the continuation for RC. Let the history be differentiated. Let
`v` have position `i` in `p`, and let `v'` have position `j`. Then the transaction reads from the
writer with position `i` and then from the writer with position `j`.
-/
theorem reads_rcCont (hd : (ofTrace (writes p ++ rcCont v v')).Differentiated)
    (hi : p[i]? = some v) (hj : p[j]? = some v') :
    (ofTrace (writes p ++ rcCont v v')).toAbs.reads ⟨0, p.length⟩ =
      [(0, ⟨0, i⟩), (0, ⟨0, j⟩)] := by
  have ht : (ofTrace (writes p ++ rcCont v v')).txn ⟨0, p.length⟩ =
      ⟨[.read 0 v, .read 0 v']⟩ := by
    rw [txn, session_writes_append]
    simp [rcCont, List.getD]
  rw [toAbs_reads, ht]
  simp [Txn.extReads, Txn.extReadsAux, resolve, writer?_eq hd hi, writer?_eq hd hj]

/-- In the abstract history of the input with the continuation for RC, only the transaction of the
continuation has a read. -/
theorem eq_of_mem_reads_rcCont {t : TxnId} {x : ℕ × TxnId}
    (h : x ∈ (ofTrace (writes p ++ rcCont v v')).toAbs.reads t) : t = ⟨0, p.length⟩ := by
  have ht := mem_of_mem_reads h
  obtain ⟨s, n⟩ := t
  rw [mem_def, session_writes_append] at ht
  by_cases hs : s = 0
  · subst hs
    have hn : n < p.length + 1 := by simpa [rcCont] using ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
    · rw [toAbs_reads, txn_writer (List.getElem?_eq_getElem hn), extReads_writeTxn] at h
      simp at h
    · rfl
  · have hs' : ¬ 0 = s := fun e => hs e.symm
    simp [rcCont, hs, hs'] at ht

/--
**Read Committed.** Let `p` have no duplicate and contain the two different values `v` and `v'`.
Then the input `writes p ++ rcCont v v'` satisfies RC if and only if `v` is before `v'` in `p`.
-/
theorem sat_rcCont_iff (hp : p.Nodup) (hv : v ∈ p) (hv' : v' ∈ p) (hne : v ≠ v') :
    ofTrace (writes p ++ rcCont v v') ⊨ .rc ↔ ltOf p v v' := by
  have hd := (oneSession_rcCont hp hv hv').1.differentiated
  constructor
  · intro hsat
    by_contra hlt
    -- Session 0 writes `v'` before `v`. Thus the read of `v'` is a stale read.
    have hji : ltOf p v' v := (ltOf_total hv hv' hne).resolve_left hlt
    obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem hv'
    have hv₂ : v ∈ q₂ := (ltOf_append_cons_right hp).mp hji
    have hsub : [v', v].Sublist (q₁ ++ v' :: q₂) :=
      ((List.singleton_sublist.mpr hv₂).cons_cons v').trans (List.sublist_append_right _ _)
    refine not_sat_ofTrace_of_stale_read (a := ⟨0, writeTxn v'⟩) (b := ⟨0, writeTxn v⟩)
      (r := ⟨0, ⟨[.read 0 v, .read 0 v']⟩⟩) hd ?_ rfl (by simp [rcCont]) ?_
      lastWrite_writeTxn lastWrite_writeTxn writes_writeTxn .rc hsat
    · exact (hsub.map fun x => (⟨0, writeTxn x⟩ : Arrival ℕ ℕ)).trans
        (List.sublist_append_left _ _)
    · simp [Txn.extReads, Txn.extReadsAux]
  · intro hlt
    have hr := reads_rcCont hd (List.getElem?_idxOf hv) (List.getElem?_idxOf hv')
    rw [sat_iff_acyclic (by decide)]
    -- Each saturation edge increases the transaction index.
    let r : TxnId → TxnId → Prop := fun a b => a.idx < b.idx
    have : IsStrictOrder TxnId r :=
      { irrefl := fun a => Nat.lt_irrefl a.idx
        trans := fun _ _ _ h₁ h₂ => Nat.lt_trans h₁ h₂ }
    refine acyclic_of_le_strictOrder (s := r) ?_
    rintro a b ((hso | hwr) | ⟨t₃, m, k, hm, hab, -, n, hnm, hn⟩)
    · exact hso.2.1
    · obtain ⟨k, hk⟩ := AbsHistory.wr_iff.mp hwr
      have hk' : (k, a) ∈ (ofTrace (writes p ++ rcCont v v')).toAbs.reads b := hk
      obtain rfl := eq_of_mem_reads_rcCont hk'
      rw [hr] at hk'
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk'
      rcases hk' with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact List.idxOf_lt_length_of_mem hv
      · exact List.idxOf_lt_length_of_mem hv'
    · obtain rfl := eq_of_mem_reads_rcCont (List.mem_of_getElem? hm)
      rw [hr] at hm hn
      have hm2 : m < 2 := by
        have := (List.getElem?_eq_some_iff.mp hm).1
        simpa using this
      obtain ⟨rfl, rfl⟩ : m = 1 ∧ n = 0 := by omega
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hm
      simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hn
      obtain ⟨-, rfl⟩ := hm
      subst hn
      exact hlt.2.2

/-! ### The levels from Read Atomic to Serializability -/

/-- A serial database can run the writers from each store `σ`. The result is the store `σ` after the
last writes of the writers. -/
theorem execAll_writes (σ : Store ℕ ℕ) (p : List ℕ) :
    execAll σ ((writes p).map Arrival.txn) =
      some (applyAll σ ((writes p).map Arrival.txn)) := by
  refine execAll_of_extReads_eq_nil σ _ fun T hT => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hT
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
  exact ⟨rfl, rfl⟩

/--
Let the list `q₁ ++ v :: (q₂ ++ v' :: q₃)` have no duplicate, and let `c` not be in the list. Then
the input with the continuation `raCont v v' c` satisfies SER.

The proof gives a serial schedule. In the schedule, each reader runs immediately after the writer
of the value that it reads.
-/
theorem ser_raCont {q₁ q₂ q₃ : List ℕ} (hp : (q₁ ++ v :: (q₂ ++ v' :: q₃)).Nodup)
    (hc : c ∉ q₁ ++ v :: (q₂ ++ v' :: q₃)) :
    ofTrace (writes (q₁ ++ v :: (q₂ ++ v' :: q₃)) ++ raCont v v' c) ⊨ .ser := by
  have hd := (oneKey_raCont (v := v) (v' := v') hp (by simp) (by simp) hc).1.differentiated
  -- The arrivals in the order of the serial schedule.
  refine sat_ser_of_exec (l' := writes q₁ ++ ⟨0, writeTxn v⟩ :: ⟨1, ⟨[.read 0 v, .write 0 c]⟩⟩ ::
    (writes q₂ ++ ⟨0, writeTxn v'⟩ :: ⟨1, ⟨[.read 0 v']⟩⟩ :: writes q₃)) (fun s => ?_) hd ?_
  · by_cases h₀ : 0 = s
    · subst h₀
      simp [writes, raCont, List.filter_map, Function.comp_def]
    · by_cases h₁ : 1 = s <;>
        simp [writes, raCont, List.filter_map, Function.comp_def, h₀, h₁]
  · simp only [List.map_append, List.map_cons, execAll_append, execAll_writes, execAll, Txn.exec,
      writeTxn, runOps, Function.update_self, ite_true, Option.bind_some, Option.isSome_some]

/--
Let `p` have no duplicate and contain `v` and `v'`, and let `c` not be in `p`. If `v` is not before
`v'` in `p`, then the input `writes p ++ raCont v v' c` violates RA.
-/
theorem not_ra_raCont (hp : p.Nodup) (hv : v ∈ p) (hv' : v' ∈ p) (hc : c ∉ p)
    (hlt : ¬ ltOf p v v') : ¬ ofTrace (writes p ++ raCont v v' c) ⊨ .ra := by
  have hd := (oneKey_raCont hp hv hv' hc).1.differentiated
  have hi := List.getElem?_idxOf hv
  have hj := List.getElem?_idxOf hv'
  have hs : (ofTrace (writes p ++ raCont v v' c)).session 1 =
      [⟨[.read 0 v, .write 0 c]⟩, ⟨[.read 0 v']⟩] := by
    rw [session_writes_append]
    simp [raCont]
  have ht₀ : (ofTrace (writes p ++ raCont v v' c)).txn ⟨1, 0⟩ = ⟨[.read 0 v, .write 0 c]⟩ := by
    rw [txn, hs]
    rfl
  have ht₁ : (ofTrace (writes p ++ raCont v v' c)).txn ⟨1, 1⟩ = ⟨[.read 0 v']⟩ := by
    rw [txn, hs]
    rfl
  have hr₀ : (ofTrace (writes p ++ raCont v v' c)).toAbs.reads ⟨1, 0⟩ = [(0, ⟨0, p.idxOf v⟩)] := by
    rw [toAbs_reads, ht₀]
    simp [Txn.extReads, Txn.extReadsAux, resolve, writer?_eq hd hi]
  have hr₁ : (ofTrace (writes p ++ raCont v v' c)).toAbs.reads ⟨1, 1⟩ =
      [(0, ⟨0, p.idxOf v'⟩)] := by
    rw [toAbs_reads, ht₁]
    simp [Txn.extReads, Txn.extReadsAux, resolve, writer?_eq hd hj]
  have hso : (ofTrace (writes p ++ raCont v v' c)).so ⟨1, 0⟩ ⟨1, 1⟩ :=
    ⟨rfl, by decide, by rw [mem_def, hs]; exact Nat.lt_succ_self 1⟩
  have hw : (ofTrace (writes p ++ raCont v v' c)).toAbs.Writes ⟨1, 0⟩ 0 := by
    rw [toAbs_writes_iff, ht₀]
    exact List.mem_singleton_self 0
  rintro ⟨co, hco⟩
  have := hco.strictTotal
  -- The writer of `v` is before the first reader, and the first reader is before the writer
  -- of `v'`.
  have h₁ : co ⟨0, p.idxOf v⟩ ⟨1, 0⟩ :=
    hco.rel_le _ _ (Or.inr (AbsHistory.wrK.wr (k := 0) (by
      rw [AbsHistory.wrK, hr₀]
      exact List.mem_singleton_self _)))
  have h₂ : co ⟨1, 0⟩ ⟨0, p.idxOf v'⟩ :=
    hco.ax ⟨1, 1⟩ 0 0 _ _ (by rw [hr₁]; rfl) (by simp) hw (Or.inl hso)
  have h₃ : co ⟨0, p.idxOf v⟩ ⟨0, p.idxOf v'⟩ := IsTrans.trans _ _ _ h₁ h₂
  by_cases hne : v = v'
  · subst hne
    exact Std.Irrefl.irrefl (r := co) _ h₃
  · have hji : ltOf p v' v := (ltOf_total hv hv' hne).resolve_left hlt
    have h₄ : co ⟨0, p.idxOf v'⟩ ⟨0, p.idxOf v⟩ :=
      hco.rel_le _ _ (Or.inl ⟨rfl, hji.2.2, mem_writer hi⟩)
    exact Std.Irrefl.irrefl (r := co) _ (IsTrans.trans _ _ _ h₃ h₄)

/--
**The levels from Read Atomic to Serializability.** Let `p` have no duplicate and contain `v` and
`v'`, and let `c` not be in `p`. Let `I` be a level from RA to SER. Then the input
`writes p ++ raCont v v' c` satisfies `I` if and only if `v` is before `v'` in `p`. The values `v`
and `v'` can be equal: then the input violates `I`.
-/
theorem sat_raCont_iff {I : Level} (hI : .ra ≤ I) (hp : p.Nodup) (hv : v ∈ p) (hv' : v' ∈ p)
    (hc : c ∉ p) : ofTrace (writes p ++ raCont v v' c) ⊨ I ↔ ltOf p v v' := by
  constructor
  · intro h
    by_contra hlt
    exact not_ra_raCont hp hv hv' hc hlt (h.mono hI)
  · intro hlt
    obtain ⟨q₁, r, rfl⟩ := List.append_of_mem hv
    obtain ⟨q₂, q₃, rfl⟩ := List.append_of_mem ((ltOf_append_cons_right hp).mp hlt)
    have hser := ser_raCont hp hc
    cases I <;> exact hser.mono (by decide)

/-! ### The writer for a single read -/

/-- Let `ofTrace (writes p ++ w)` be differentiated and let `x ∈ p`. A transaction whose only
operation reads `x` from key 0 reads from `⟨0, p.idxOf x⟩`. -/
theorem reads_of_single_read {t : TxnId} {x : ℕ}
    (hd : (ofTrace (writes p ++ w)).Differentiated) (hx : x ∈ p)
    (ht : (ofTrace (writes p ++ w)).txn t = ⟨[.read 0 x]⟩) :
    ((ofTrace (writes p ++ w)).toAbs.reads t)[0]? = some (0, ⟨0, p.idxOf x⟩) := by
  rw [toAbs_reads, ht]
  simp [Txn.extReads, Txn.extReadsAux, resolve, writer?_eq hd (List.getElem?_idxOf hx)]

end IsolationMonitoring.OneKey
