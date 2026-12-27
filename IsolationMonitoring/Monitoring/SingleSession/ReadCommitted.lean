module

public import IsolationMonitoring.Monitoring.Bits
public import IsolationMonitoring.Monitoring.SingleSession.Basic

/-!
# Read Committed with one session and one key

Let an input have one session and one key. Let each of its transactions have one operation, which
writes one value, and let these values be different. Then one more transaction reads two different
values `v` and `w` of the input, in this order. RC permits these reads if and only if the writer of
`v` is before the writer of `w` (`sat_rc_iff`).

Thus these reads test the order of two transactions. This file gives a family of `2 ^ N` inputs
with the same values in different orders. The inputs are distinguishable in pairs for RC.

Each transaction that writes has one write in this file. The file has no statement about the order
of two writes in one transaction.

## Main definitions

* `OneSessionOneKey l`: the input `l` is writer-first, each arrival is in session 0, and each
  operation uses key 0.
* `writes xs`: one transaction of session 0 for each value of the list `xs`. The transaction
  writes the value to key 0.
* `readPair v w`: one transaction of session 0 that reads the values `v` and `w` of key 0, in
  this order.
* `pairValues b N`: the values of the family for the bits `b`. For each `i < N`, the list
  contains `2 * i` and `2 * i + 1`. The value `2 * i` is first if and only if `b i` is `false`.
* `family N m`: the input with the values `pairValues m.testBit N`.

## Main statements

* `sat_rc_iff`: let `v` and `w` be two different members of the list `xs`, and let `xs` have no
  duplicate. The history of `writes xs` and then `readPair v w` satisfies RC if and only if `v` is
  before `w` in `xs`.
* `distinguishable_family`: two inputs of the family with different indices below `2 ^ N` are
  distinguishable for RC.
* `spaceLowerBound_rc`: **the space lower bound holds for RC on inputs with one session and one
  key.**
-/

@[expose] public section

namespace IsolationMonitoring.SingleSession

open History OnlineChecker

/--
The writer-first inputs with one session and one key: each arrival is in session 0 and each
operation uses key 0.
-/
def OneSessionOneKey (l : List (Arrival ℕ ℕ)) : Prop :=
  Admissible.writerFirst l ∧ ∀ a ∈ l, a.sid = 0 ∧ ∀ o ∈ a.txn.ops, o.key = 0

theorem OneSessionOneKey.singleSession {l : List (Arrival ℕ ℕ)} (h : OneSessionOneKey l) :
    SingleSession l := ⟨0, fun a ha => (h.2 a ha).1⟩

/-! ### General lemmas

These lemmas are about inputs with all arrivals in session 0.
-/

section SessionZero

variable {κ ν : Type} {l : List (Arrival κ ν)}

/-- Session 0 contains all transactions of the input. -/
theorem session_zero (h : ∀ a ∈ l, a.sid = 0) :
    (ofTrace l).session 0 = l.map Arrival.txn := by
  rw [session_ofTrace, List.filter_eq_self.mpr fun a ha => decide_eq_true (h a ha)]

/-- The identifiers are the positions of the input in session 0. -/
theorem mem_iff_of_session_zero (h : ∀ a ∈ l, a.sid = 0) {t : TxnId} :
    t ∈ ofTrace l ↔ ∃ i < l.length, t = ⟨0, i⟩ := by
  constructor
  · intro ht
    obtain ⟨a, ha, hs, -⟩ := exists_arrival_of_mem_ofTrace ht
    obtain ⟨s, i⟩ := t
    have hs' : s = 0 := hs.symm.trans (h a ha)
    subst hs'
    rw [mem_def, session_zero h, List.length_map] at ht
    exact ⟨i, ht, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    rw [mem_def, session_zero h, List.length_map]
    exact hi

/-- The transaction with position `i` is the transaction of the arrival with position `i`. -/
theorem txn_of_session_zero (h : ∀ a ∈ l, a.sid = 0) {i : ℕ} (hi : i < l.length) :
    (ofTrace l).txn ⟨0, i⟩ = l[i].txn := by
  have hi' : i < (l.map Arrival.txn).length := by rwa [List.length_map]
  rw [txn, session_zero h, List.getD_eq_getElem _ _ hi', List.getElem_map]

end SessionZero

/-! ### The writers and the reader -/

/-- One transaction of session 0 for each value. It writes the value to key 0. -/
def writes (xs : List ℕ) : List (Arrival ℕ ℕ) := xs.map fun v => ⟨0, ⟨[.write 0 v]⟩⟩

/-- One transaction of session 0 that reads the values `v` and `w` of key 0, in this order. -/
def readPair (v w : ℕ) : Arrival ℕ ℕ := ⟨0, ⟨[.read 0 v, .read 0 w]⟩⟩

variable {xs : List ℕ} {v w : ℕ}

@[simp] theorem length_writes : (writes xs).length = xs.length := List.length_map _

theorem lastWrite_write (v k : ℕ) :
    (⟨[.write 0 v]⟩ : Txn ℕ ℕ).lastWrite k = if k = 0 then some v else none := by
  simp [Txn.lastWrite, Txn.bufAux, Function.update_apply]

theorem extReads_readPair : (readPair v w).txn.extReads = [(0, v), (0, w)] := rfl

theorem lastWrite_readPair (k : ℕ) : (readPair v w).txn.lastWrite k = none := rfl

/-- Each value of the list has a writer. -/
theorem exists_writer {u : ℕ} (hu : u ∈ xs) : ∃ b ∈ writes xs, b.txn.lastWrite 0 = some u :=
  ⟨_, List.mem_map_of_mem hu, lastWrite_write u 0⟩

/-- The number of operations is the number of values. -/
theorem ops_writes (xs : List ℕ) : (Params.ofTrace (writes xs)).ops = xs.length := by
  refine (numOps_ofTrace _).trans ?_
  simp [writes, Txn.size, Function.comp_def]

theorem sid_writes : ∀ a ∈ writes xs, a.sid = 0 ∧ ∀ o ∈ a.txn.ops, o.key = 0 := by
  intro a ha
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
  simp

theorem sid_writes_readPair :
    ∀ a ∈ writes xs ++ [readPair v w], a.sid = 0 ∧ ∀ o ∈ a.txn.ops, o.key = 0 := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact sid_writes a ha
  · rw [List.mem_singleton] at ha
    subst ha
    simp [readPair]

private theorem sid_zero : ∀ a ∈ writes xs ++ [readPair v w], a.sid = 0 :=
  fun a ha => (sid_writes_readPair a ha).1

/-! ### Admissibility -/

/-- The input without a reader is admissible if the values are different. -/
theorem oneSessionOneKey_writes (hxs : xs.Nodup) : OneSessionOneKey (writes xs) := by
  refine ⟨Admissible.writerFirst_of_extReads_eq_nil ?_ fun a ha => ?_, sid_writes⟩
  · refine differentiated_ofTrace_iff.mpr (List.pairwise_map.mpr (hxs.imp ?_))
    intro v w hne k u hv hw
    rw [lastWrite_write] at hv hw
    split at hv
    · exact hne (Option.some.inj (hv.trans (by simpa [*] using hw.symm)))
    · cases hv
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    exact ⟨rfl, rfl⟩

/-- The input with the reader is admissible if the values are different and `v` and `w` have
writers. -/
theorem oneSessionOneKey_writes_readPair (hxs : xs.Nodup) (hv : v ∈ xs) (hw : w ∈ xs) :
    OneSessionOneKey (writes xs ++ [readPair v w]) := by
  have h := (oneSessionOneKey_writes hxs).1
  refine ⟨Admissible.writerFirst_concat_iff.mpr ⟨h, differentiated_ofTrace_concat_iff.mpr
    ⟨h.differentiated, fun b _ k u _ => ?_⟩, rfl, fun kv hkv => ?_⟩, sid_writes_readPair⟩
  · rw [lastWrite_readPair]
    simp
  · rw [extReads_readPair] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl
    · exact writer?_ofTrace_isSome_iff.mpr (exists_writer hv)
    · exact writer?_ofTrace_isSome_iff.mpr (exists_writer hw)

/-! ### The abstract history with the reader -/

theorem txn_writer {i : ℕ} (hi : i < xs.length) :
    (ofTrace (writes xs ++ [readPair v w])).txn ⟨0, i⟩ = ⟨[.write 0 xs[i]]⟩ := by
  rw [txn_of_session_zero sid_zero (by simp; omega),
    List.getElem_append_left (by simpa using hi)]
  simp [writes]

theorem txn_reader :
    (ofTrace (writes xs ++ [readPair v w])).txn ⟨0, xs.length⟩ = (readPair v w).txn := by
  rw [txn_of_session_zero sid_zero (by simp)]
  simp

/-- A transaction of the history is a writer or the reader. -/
theorem mem_cases {t : TxnId} (ht : t ∈ ofTrace (writes xs ++ [readPair v w])) :
    (∃ i, ∃ _ : i < xs.length, t = ⟨0, i⟩) ∨ t = ⟨0, xs.length⟩ := by
  obtain ⟨i, hi, rfl⟩ := (mem_iff_of_session_zero sid_zero).mp ht
  simp only [List.length_append, length_writes, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr rfl

/-- Let `xs` have no duplicate, and let `v`, `w`, and `u` be members of `xs`. The writer of `u` is
the transaction at the position of `u` in `xs`. -/
theorem writer?_eq (hxs : xs.Nodup) (hv : v ∈ xs) (hw : w ∈ xs) {u : ℕ} (hu : u ∈ xs) :
    (ofTrace (writes xs ++ [readPair v w])).writer? 0 u = some ⟨0, xs.idxOf u⟩ := by
  have hi : xs.idxOf u < xs.length := List.idxOf_lt_length_of_mem hu
  refine (writer?_eq_some_iff (oneSessionOneKey_writes_readPair hxs hv hw).1.differentiated).mpr
    ⟨(mem_iff_of_session_zero sid_zero).mpr ⟨_, by simp; omega, rfl⟩, ?_⟩
  rw [txn_writer hi, lastWrite_write]
  simp

theorem reads_reader (hxs : xs.Nodup) (hv : v ∈ xs) (hw : w ∈ xs) :
    (ofTrace (writes xs ++ [readPair v w])).toAbs.reads ⟨0, xs.length⟩ =
      [(0, ⟨0, xs.idxOf v⟩), (0, ⟨0, xs.idxOf w⟩)] := by
  rw [toAbs_reads, txn_reader, extReads_readPair]
  simp [-ofTrace_concat, resolve, writer?_eq hxs hv hw hv, writer?_eq hxs hv hw hw]

theorem reads_writer {i : ℕ} (hi : i < xs.length) :
    (ofTrace (writes xs ++ [readPair v w])).toAbs.reads ⟨0, i⟩ = [] := by
  rw [toAbs_reads, txn_writer hi]
  rfl

theorem writes_writer {i : ℕ} (hi : i < xs.length) :
    (ofTrace (writes xs ++ [readPair v w])).toAbs.Writes ⟨0, i⟩ 0 := by
  rw [toAbs_writes_iff, txn_writer hi]
  exact List.mem_cons_self

theorem so_iff {i j : ℕ} (hj : j ≤ xs.length) :
    (ofTrace (writes xs ++ [readPair v w])).so ⟨0, i⟩ ⟨0, j⟩ ↔ i < j :=
  ⟨fun h => h.2.1, fun h => ⟨rfl, h,
    (mem_iff_of_session_zero sid_zero).mpr ⟨j, by simp; omega, rfl⟩⟩⟩

/-! ### Read Committed gives the order of two writers -/

/--
**Read Committed tests the order of two writers.** Let `xs` have no duplicate, and let `v` and
`w` be two different members of `xs`. After one transaction for each value of `xs`, a transaction
reads `v` and then `w`. The history satisfies RC if and only if `v` is before `w` in `xs`.
-/
theorem sat_rc_iff (hxs : xs.Nodup) (hv : v ∈ xs) (hw : w ∈ xs) (hne : v ≠ w) :
    ofTrace (writes xs ++ [readPair v w]) ⊨ .rc ↔ ltOf xs v w := by
  have hiv : xs.idxOf v < xs.length := List.idxOf_lt_length_of_mem hv
  have hiw : xs.idxOf w < xs.length := List.idxOf_lt_length_of_mem hw
  have hreads := reads_reader hxs hv hw
  constructor
  · rintro ⟨co, hco⟩
    have := hco.strictTotal
    rcases ltOf_total hv hw hne with h | h
    · exact h
    · have h₁ : co ⟨0, xs.idxOf w⟩ ⟨0, xs.idxOf v⟩ :=
        hco.rel_le _ _ (Or.inl ((so_iff hiv.le).mpr h.2.2))
      have h₂ : co ⟨0, xs.idxOf v⟩ ⟨0, xs.idxOf w⟩ := by
        refine hco.ax ⟨0, xs.length⟩ 1 0 _ _ (by rw [hreads]; rfl) (fun e => ?_)
          (writes_writer hiv) ⟨0, Nat.zero_lt_one, by rw [hreads]; rfl⟩
        exact hne ((List.idxOf_inj hv).mp (TxnId.mk.inj e).2)
      exact absurd (IsTrans.trans _ _ _ h₁ h₂) (Std.Irrefl.irrefl _)
  · intro h
    refine sat_iff_exists_perm.mpr ⟨_, arrivalOrder_perm _, fun a b hab => ?_,
      fun t₃ j k t₁ t₂ hr _ _ hp => ?_⟩
    · refine ltOf_arrivalOrder_of_so ?_
      rcases hab with hab | hab
      · exact hab
      · obtain ⟨⟨k, t⟩, hmem, rfl⟩ := List.mem_map.mp hab
        rcases mem_cases (mem_of_mem_reads hmem) with ⟨i, hi, rfl⟩ | rfl
        · rw [reads_writer hi] at hmem
          exact absurd hmem List.not_mem_nil
        · rw [hreads] at hmem
          simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
          rcases hmem with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact (so_iff le_rfl).mpr hiv
          · exact (so_iff le_rfl).mpr hiw
    · refine ltOf_arrivalOrder_of_so ?_
      obtain ⟨i, hij, hi⟩ := hp
      rcases mem_cases (mem_of_mem_reads (List.mem_of_getElem? hr)) with ⟨n, hn, rfl⟩ | rfl
      · rw [reads_writer hn] at hr
        simp at hr
      · rw [hreads] at hr hi
        have hj : j < 2 := (List.getElem?_eq_some_iff.mp hr).1
        obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
        cases hr
        cases hi
        exact (so_iff hiw.le).mpr h.2.2

/-! ### The family of inputs -/

/--
The values of the family for the bits `b`. For each `i < N`, the list contains the values
`2 * i` and `2 * i + 1`. If `b i` is `false`, `2 * i` is first. If `b i` is `true`, the two values
are exchanged.
-/
def pairValues (b : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | N + 1 => pairValues b N ++ if b N then [2 * N + 1, 2 * N] else [2 * N, 2 * N + 1]

variable {b : ℕ → Bool} {N : ℕ}

@[simp] theorem mem_pairValues {u : ℕ} : u ∈ pairValues b N ↔ u < 2 * N := by
  induction N with
  | zero => simp [pairValues]
  | succ N ih =>
    rw [pairValues, List.mem_append, ih]
    split <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega

theorem nodup_pairValues : (pairValues b N).Nodup := by
  induction N with
  | zero => exact List.nodup_nil
  | succ N ih =>
    rw [pairValues]
    refine List.nodup_append.mpr ⟨ih, by split <;> simp, fun u hu u' hu' => ?_⟩
    rw [mem_pairValues] at hu
    split at hu' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hu' <;> omega

@[simp] theorem length_pairValues : (pairValues b N).length = 2 * N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [pairValues, List.length_append, ih]
    split <;> simp <;> omega

/-- Let `i < N`. The value `2 * i` is before the value `2 * i + 1` if and only if the bit `i` is
`false`. -/
theorem ltOf_pairValues {i : ℕ} (hi : i < N) :
    ltOf (pairValues b N) (2 * i) (2 * i + 1) ↔ b i = false := by
  have hmem₁ : 2 * i ∈ pairValues b N := mem_pairValues.mpr (by omega)
  have hmem₂ : 2 * i + 1 ∈ pairValues b N := mem_pairValues.mpr (by omega)
  have key : (pairValues b N).idxOf (2 * i) < (pairValues b N).idxOf (2 * i + 1) ↔
      b i = false := by
    clear hmem₁ hmem₂
    induction N with
    | zero => omega
    | succ N ih =>
      rw [pairValues]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [List.idxOf_append_of_mem (mem_pairValues.mpr (by omega)),
          List.idxOf_append_of_mem (mem_pairValues.mpr (by omega))]
        exact ih hi
      · rw [List.idxOf_append_of_notMem (by simp), List.idxOf_append_of_notMem (by simp)]
        cases b i <;> simp
  exact ⟨fun h => key.mp h.2.2, fun h => ⟨hmem₁, hmem₂, key.mpr h⟩⟩

/-- The input of the family with the index `m`. The bits of `m` give the order of each pair. -/
def family (N m : ℕ) : List (Arrival ℕ ℕ) := writes (pairValues m.testBit N)

theorem oneSessionOneKey_family (N m : ℕ) : OneSessionOneKey (family N m) :=
  oneSessionOneKey_writes nodup_pairValues

/-- Each input of the family has `2 * N` operations. -/
theorem ops_family (N m : ℕ) : (Params.ofTrace (family N m)).ops = 2 * N :=
  (ops_writes _).trans length_pairValues

/-- Let `i < N`. After an input of the family, a transaction reads `2 * i` and then `2 * i + 1`. The
history satisfies RC if and only if the bit `i` of the index is `false`. -/
theorem sat_rc_family_iff {m i : ℕ} (hi : i < N) :
    ofTrace (family N m ++ [readPair (2 * i) (2 * i + 1)]) ⊨ .rc ↔ m.testBit i = false :=
  (sat_rc_iff nodup_pairValues (mem_pairValues.mpr (by omega)) (mem_pairValues.mpr (by omega))
    (by omega)).trans (ltOf_pairValues hi)

/-- Two inputs of the family with different indices below `2 ^ N` are distinguishable for RC. -/
theorem distinguishable_family {m m' : ℕ} (hm : m < 2 ^ N) (hm' : m' < 2 ^ N) (hne : m ≠ m') :
    Distinguishable .rc OneSessionOneKey (family N m) (family N m') := by
  obtain ⟨i, hiN, hi, -⟩ := exists_first_testBit_ne hm hm' hne
  have hadm : ∀ m, OneSessionOneKey (family N m ++ [readPair (2 * i) (2 * i + 1)]) := fun m =>
    oneSessionOneKey_writes_readPair nodup_pairValues (mem_pairValues.mpr (by omega))
      (mem_pairValues.mpr (by omega))
  refine ⟨_, hadm m, hadm m', ?_⟩
  rw [sat_rc_family_iff hiN, sat_rc_family_iff hiN]
  cases h : m.testBit i <;> cases h' : m'.testBit i <;> simp_all

/--
**Read Committed has the space lower bound with one session and one key.** For each `N`, `2 ^ N`
inputs with `2 * N` operations are distinguishable in pairs.
-/
theorem spaceLowerBound_rc : Targets.SpaceLowerBound .rc OneSessionOneKey := by
  refine ⟨2, fun N => ⟨fun m => family N m, fun m => ?_, fun m m' hne => ?_⟩⟩
  · rw [ops_family]
    omega
  · exact distinguishable_family m.isLt m'.isLt fun h => hne (Fin.ext h)

end IsolationMonitoring.SingleSession
