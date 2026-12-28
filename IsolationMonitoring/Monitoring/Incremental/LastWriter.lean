module

public import IsolationMonitoring.Monitoring.Incremental.Count

/-!
# The incremental checker with the last writer of each session

Let a new transaction `t` read key `k` from `t₁`. A transaction is an eligible writer for this
read if it writes `k` and the premise of the level holds for it and the read. For Causal
Consistency, the premise says that the writer is a predecessor of `t` by session order and
write-read. The axiom gives an inferred edge `(t₂, t₁)` for each eligible writer `t₂` with
`t₂ ≠ t₁`. The transaction `t₁` can be an eligible writer, but it gives no edge.

The checker of this file uses the last eligible writer of each session. A session with no
eligible writer gives no edge.

* In a session that is not the session of `t₁`, the edge from the last eligible writer is
  sufficient. Each earlier eligible writer reaches it by the session order.
* In the session of `t₁`, the checker adds no edge. A local test examines if the last eligible
  writer is after `t₁`. If it is after `t₁`, the history has a violation. The session order goes
  from `t₁` to the writer, and the axiom gives the opposite edge. If it is not after `t₁`, the
  session order contains each inferred edge from this session.

The local test examines only the session of `t₁`. It examines only eligible writers. A later
writer of `k` in this session that is not eligible is not a violation.

Thus the checker adds at most `k - 1` inferred edges for each external read, if the history has
`k` sessions.

## Scope

The definition `lastWriterChecker` accepts each level, each implementation, and each input. The
correctness theorem has three hypotheses: `I ≤ cc`, a correct implementation (`M.Correct`), and an
input that satisfies `Admissible.prefixResolved`.

The bound counts the queries of the program only. The search for the eligible writers has no cost
in this model (see `Monitoring/Incremental/Count.lean`).

## Main definitions

* `Incremental.lastBelow p n`: the largest index below `n` that satisfies `p`.
* `Incremental.lastWriter? I H t₃ k j s`: the last eligible writer of key `k` in session `s` for
  the read `j` of `t₃`.
* `Incremental.readEdges I H t₃ r`: the edges for one external read `r` of `t₃`.
* `Incremental.readBad I H t₃ r`: the local test for one external read `r` of `t₃`.
* `Incremental.lastWriterRule I`: the edge rule of the last eligible writers.
* `Incremental.lastWriterChecker I M`: the incremental checker of this rule.

## Main statements

* `Incremental.lastWriterChecker_monitors`: for each `I ≤ cc` and each correct implementation
  `M`, this checker monitors `I` on `prefixResolved` inputs.
* `Incremental.length_readEdges_le`: the checker adds at most `k - 1` inferred edges for each
  external read.
* `Incremental.stepQueries_lastWriterChecker_le`: the bound on the number of queries of one step.

The names with `_of_writerFirst` give the same statements for writer-first inputs.
-/

@[expose] public section

namespace IsolationMonitoring.Incremental

open History Relation Cslib.Algorithms.Lean

/-! ### General lemmas -/

/-- The largest index below `n` that satisfies `p`. -/
def lastBelow (p : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | n + 1 => if p n then some n else lastBelow p n

theorem lastBelow_some {p : ℕ → Bool} {n i : ℕ} (h : lastBelow p n = some i) :
    i < n ∧ p i = true := by
  induction n with
  | zero => exact absurd h (by simp [lastBelow])
  | succ n ih =>
    unfold lastBelow at h
    split at h
    · rename_i hp
      obtain rfl := Option.some.inj h
      exact ⟨Nat.lt_succ_self _, hp⟩
    · exact ⟨Nat.lt_succ_of_lt (ih h).1, (ih h).2⟩

theorem exists_lastBelow {p : ℕ → Bool} {n i : ℕ} (hi : i < n) (hp : p i = true) :
    ∃ m, lastBelow p n = some m ∧ i ≤ m := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    unfold lastBelow
    split
    · exact ⟨n, rfl, Nat.lt_succ_iff.mp hi⟩
    · rename_i hn
      exact ih (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) fun e => hn (e ▸ hp))

/-! ### The rule of the last eligible writers -/

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]

/-- The test for an eligible writer `t₂` of the read `j` of `t₃`. It is `true` if `t₂` writes key
`k` and the premise of the level `I` holds for `t₂` and the read. -/
def writerTest (I : Level) (H : History κ ν) (t₃ : TxnId) (k : κ) (j : ℕ) (t₂ : TxnId) : Bool :=
  decide (k ∈ H.toAbs.writeKeys t₂ ∧ I.premiseFin H.toAbs H.ids (fun _ _ => False) t₂ t₃ j)

/-- The last eligible writer in session `s`. An eligible writer writes key `k`, and the premise of
the level `I` holds for it and the read `j` of `t₃`. The result is `none` if the session has no
eligible writer. -/
def lastWriter? (I : Level) (H : History κ ν) (t₃ : TxnId) (k : κ) (j s : ℕ) : Option TxnId :=
  (lastBelow (fun i => writerTest I H t₃ k j ⟨s, i⟩) (H.session s).length).map (TxnId.mk s)

/-- The edges for one external read `r = ((k, t₁), j)` of `t₃`. The session of `t₁` gives no edge.
Each other session with an eligible writer gives one edge, from its last eligible writer to `t₁`.
The source is different from `t₁`, because the sessions are different. -/
def readEdges (I : Level) (H : History κ ν) (t₃ : TxnId) (r : (κ × TxnId) × ℕ) :
    List (TxnId × TxnId) :=
  ((List.range H.numSessions).filter fun s => s ≠ r.1.2.sid).filterMap fun s =>
    (lastWriter? I H t₃ r.1.1 r.2 s).map fun w => (w, r.1.2)

/-- The local test for one external read `r = ((k, t₁), j)` of `t₃`. It is `true` if the last
eligible writer in the session of `t₁` is after `t₁`. It examines no other session, and it ignores
the writers that are not eligible. -/
def readBad (I : Level) (H : History κ ν) (t₃ : TxnId) (r : (κ × TxnId) × ℕ) : Bool :=
  (lastWriter? I H t₃ r.1.1 r.2 r.1.2.sid).any fun w => decide (r.1.2.idx < w.idx)

/-- The edge rule of the last eligible writers. It uses `readEdges` and `readBad` for each external
read of the new transaction. -/
def lastWriterRule (I : Level) : EdgeRule κ ν where
  edges H a := ((H.add a).toAbs.reads (H.nextId a.sid)).zipIdx.flatMap
    (readEdges I (H.add a) (H.nextId a.sid))
  bad H a := ((H.add a).toAbs.reads (H.nextId a.sid)).zipIdx.any
    (readBad I (H.add a) (H.nextId a.sid))

section Spec

variable {I : Level} {H : History κ ν} {t₁ t₂ t₃ w : TxnId} {k : κ} {j s : ℕ}

theorem writerTest_iff : writerTest I H t₃ k j t₂ = true ↔
    H.toAbs.Writes t₂ k ∧ I.premise H.toAbs (fun _ _ => False) t₂ t₃ j := by
  rw [writerTest, decide_eq_true_eq, Level.premiseFin_iff (toAbs_support H)]
  exact Iff.rfl

/-- The last eligible writer is in the session, it writes the key, and the premise holds for
it. -/
theorem lastWriter?_some (h : lastWriter? I H t₃ k j s = some w) :
    w.sid = s ∧ H.toAbs.Writes w k ∧ I.premise H.toAbs (fun _ _ => False) w t₃ j := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, writerTest_iff.mp (lastBelow_some hi).2⟩

/-- Each eligible writer of the session is not after the last eligible writer. -/
theorem exists_lastWriter? (hw : H.toAbs.Writes t₂ k)
    (hp : I.premise H.toAbs (fun _ _ => False) t₂ t₃ j) :
    ∃ w, lastWriter? I H t₃ k j t₂.sid = some w ∧ t₂.idx ≤ w.idx := by
  obtain ⟨m, hm, hle⟩ := exists_lastBelow
    (p := fun i => writerTest I H t₃ k j ⟨t₂.sid, i⟩) (mem_of_toAbs_writes hw)
    (writerTest_iff.mpr ⟨hw, hp⟩)
  exact ⟨⟨t₂.sid, m⟩, Option.map_eq_some_iff.mpr ⟨m, hm, rfl⟩, hle⟩

/-- An edge of the rule goes from the last eligible writer of a different session to the writer
that the transaction reads. -/
theorem mem_readEdges {r : (κ × TxnId) × ℕ} {e : TxnId × TxnId} :
    e ∈ readEdges I H t₃ r ↔ e.2 = r.1.2 ∧ e.1.sid ≠ r.1.2.sid ∧
      lastWriter? I H t₃ r.1.1 r.2 e.1.sid = some e.1 := by
  obtain ⟨u, v⟩ := e
  simp only [readEdges, List.mem_filterMap, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨s, ⟨-, hs⟩, w, hw, rfl, rfl⟩
    obtain rfl := (lastWriter?_some hw).1
    exact ⟨rfl, hs, hw⟩
  · rintro ⟨rfl, hs, hw⟩
    exact ⟨u.sid, ⟨sid_lt_of_mem (mem_of_toAbs_writes (lastWriter?_some hw).2.1), hs⟩,
      u, hw, rfl, rfl⟩

/-- **At most `k - 1` inferred edges for each external read.** Here `k` is the number of sessions
of the history, and `r` is a read of `t₃` with its writer. -/
theorem length_readEdges_le {r : (κ × TxnId) × ℕ} (hr : r.1.2 ∈ H) :
    (readEdges I H t₃ r).length ≤ H.numSessions - 1 := by
  have hlen : ((List.range H.numSessions).filter fun s => s ≠ r.1.2.sid).length =
      H.numSessions - 1 := by
    have hmem : r.1.2.sid ∈ List.range H.numSessions := List.mem_range.mpr (sid_lt_of_mem hr)
    have h := List.length_erase_of_mem hmem
    rw [List.nodup_range.erase_eq_filter, List.length_range] at h
    rw [← h]
    congr 1
  exact (List.length_filterMap_le _ _).trans hlen.le

end Spec

/-! ### Correctness -/

variable {I : Level} {M : ReachImpl TxnId} {l : List (Arrival κ ν)} {a : Arrival κ ν}

/-- The rule of the last eligible writers is adequate for each level. The correctness of its
checker needs `I ≤ cc` (`lastWriterChecker_monitors`). -/
theorem lastWriterRule_adequate (I : Level) :
    (lastWriterRule I : EdgeRule κ ν).Adequate I where
  edges_sound l a _ e he := by
    rw [ofTrace_concat]
    obtain ⟨⟨⟨k, t₁⟩, j⟩, hr, he⟩ := List.mem_flatMap.mp he
    obtain ⟨h₁, hs, hlast⟩ := mem_readEdges.mp he
    obtain ⟨-, hw, hp⟩ := lastWriter?_some hlast
    obtain ⟨u, v⟩ := e
    obtain rfl : v = t₁ := h₁
    exact Or.inr ⟨_, j, k, List.mem_zipIdx_iff_getElem?.mp hr, fun e => hs (congrArg _ e), hw, hp⟩
  bad_sound l a _ hbad hsat := by
    rw [ofTrace_concat] at hsat
    obtain ⟨⟨⟨k, t₁⟩, j⟩, hr, hb⟩ := List.any_eq_true.mp hbad
    obtain ⟨w, hlast, hlt⟩ := (Option.any_eq_true _ _).mp hb
    have hlt : t₁.idx < w.idx := of_decide_eq_true hlt
    obtain ⟨hs, hw, hp⟩ := lastWriter?_some hlast
    have hso : ((ofTrace l).add a).so t₁ w := ⟨hs.symm, hlt, mem_of_toAbs_writes hw⟩
    obtain ⟨co, hco⟩ := hsat
    have := hco.strictTotal
    have h₁ : co t₁ w := hco.rel_le _ _ (Or.inl hso)
    have h₂ : co w t₁ := by
      refine hco.ax _ j k t₁ w (List.mem_zipIdx_iff_getElem?.mp hr) ?_ hw
        (Level.premise_mono_co (fun _ _ h => h.elim) hp)
      rintro rfl
      exact Nat.lt_irrefl _ hlt
    exact Std.Irrefl.irrefl (r := co) t₁ (IsTrans.trans _ _ _ h₁ h₂)
  complete l a _ hbad t₂ t₁ h := by
    rw [ofTrace_concat] at h ⊢
    obtain ⟨j, k, hj, hne, hw, hp⟩ := h
    obtain ⟨w, hlast, hle⟩ := exists_lastWriter? hw hp
    have hr : ((k, t₁), j) ∈
        (((ofTrace l).add a).toAbs.reads ((ofTrace l).nextId a.sid)).zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr hj
    obtain ⟨hws, hww, -⟩ := lastWriter?_some hlast
    by_cases hs : t₂.sid = t₁.sid
    · have hnb : ¬ t₁.idx < w.idx := by
        intro hlt
        refine Bool.eq_false_iff.mp hbad (List.any_eq_true.mpr ⟨_, hr, ?_⟩)
        exact (Option.any_eq_true _ _).mpr ⟨w, hs ▸ hlast, decide_eq_true hlt⟩
      have hidx : t₂.idx ≠ t₁.idx := fun e => hne (congrArg₂ TxnId.mk hs e)
      exact TransGen.single (Or.inl (Or.inl ⟨hs, by omega,
        writer_mem_of_mem_reads (List.mem_of_getElem? hj)⟩))
    · have he : FinRel.toRel ((lastWriterRule I).edges (ofTrace l) a) w t₁ := by
        refine List.mem_flatMap.mpr ⟨_, hr, mem_readEdges.mpr ⟨rfl, ?_, ?_⟩⟩
        · change w.sid ≠ t₁.sid
          rw [hws]
          exact hs
        · change lastWriter? _ _ _ _ _ w.sid = _
          rw [hws]
          exact hlast
      by_cases hi : t₂.idx = w.idx
      · have hw₂ : t₂ = w := congrArg₂ TxnId.mk hws.symm hi
        exact TransGen.single (Or.inr (hw₂ ▸ he))
      · exact TransGen.head (Or.inl (Or.inl ⟨hws.symm, by omega, mem_of_toAbs_writes hww⟩))
          (TransGen.single (Or.inr he))

/--
The incremental checker that adds, for each external read, only the inferred edges from the last
eligible writer of each session.

The definition accepts each level, each implementation, and each input. The theorem
`lastWriterChecker_monitors` gives correct verdicts under three hypotheses: `I ≤ cc`, `M.Correct`,
and an input that satisfies `prefixResolved`.

Two theorems give limits, for a correct implementation and for natural numbers as keys and values.
On writer-first inputs, the checker monitors `I` only if `I ≤ cc`
(`lastWriterChecker_monitors_iff`). It does not monitor a weak level on the set of all clean inputs
(`lastWriterChecker_not_monitors_clean`). The second theorem does not give the largest set of inputs
with correct verdicts.
-/
def lastWriterChecker (I : Level) (M : ReachImpl TxnId) : OnlineChecker κ ν :=
  checkerOf (lastWriterRule I) M

/--
**Correctness of the checker with the last eligible writers.** For each level `I ≤ cc` and each
correct implementation `M` of the queries, the checker monitors `I` on the inputs that satisfy
`prefixResolved`.
-/
theorem lastWriterChecker_monitors (hI : I ≤ .cc) (hM : M.Correct) :
    (lastWriterChecker I M : OnlineChecker κ ν).Monitors I Admissible.prefixResolved :=
  checkerOf_monitors hI hM (lastWriterRule_adequate I)

/-- **Correctness of the checker with the last eligible writers** (`lastWriterChecker_monitors`) on
writer-first inputs, for `I ≤ cc` and a correct implementation `M`. -/
theorem lastWriterChecker_monitors_of_writerFirst (hI : I ≤ .cc) (hM : M.Correct) :
    (lastWriterChecker I M : OnlineChecker κ ν).Monitors I Admissible.writerFirst :=
  checkerOf_monitors_of_writerFirst hI hM (lastWriterRule_adequate I)

/-- For `I ≤ cc` and correct implementations, the two incremental checkers give the same verdict on
each `prefixResolved` input. -/
theorem lastWriterChecker_verdictAfter_eq {M₁ M₂ : ReachImpl TxnId} (hI : I ≤ .cc)
    (h₁ : M₁.Correct) (h₂ : M₂.Correct) (hw : Admissible.prefixResolved l) :
    (lastWriterChecker I M₁).verdictAfter l = (checker I M₂).verdictAfter l := by
  rw [Bool.eq_iff_iff, lastWriterChecker_monitors hI h₁ l hw, checker_monitors hI h₂ l hw]

/-- The two incremental checkers give the same verdict (`lastWriterChecker_verdictAfter_eq`) on
each writer-first input, under the same hypotheses. -/
theorem lastWriterChecker_verdictAfter_eq_of_writerFirst {M₁ M₂ : ReachImpl TxnId} (hI : I ≤ .cc)
    (h₁ : M₁.Correct) (h₂ : M₂.Correct) (hw : Admissible.writerFirst l) :
    (lastWriterChecker I M₁).verdictAfter l = (checker I M₂).verdictAfter l :=
  lastWriterChecker_verdictAfter_eq hI h₁ h₂ hw.prefixResolved

/-! ### The number of edges and queries -/

/-- One step adds at most `k - 1` pairs of the rule for each external read of the new transaction.
Here `k` is the number of sessions after the arrival. -/
theorem length_newEdges_lastWriter_le (hw : Admissible.prefixResolved (l ++ [a])) :
    (newEdges (lastWriterRule I) ((lastWriterChecker I M).run l).1 a).length ≤
      ((ofTrace (l ++ [a])).numSessions - 1) * a.txn.extReads.length := by
  have hres := hw.readsResolved
  rw [ofTrace_concat] at hres ⊢
  have hlen : (((ofTrace l).add a).toAbs.reads ((ofTrace l).nextId a.sid)).length =
      a.txn.extReads.length := by
    rw [length_reads hres, add, txn_push_nextId]
  have hhist : ((lastWriterChecker I M).run l).1.hist = ofTrace l :=
    checkerOf_hist (lastWriterRule I) M l
  have h := length_flatMap_le (((ofTrace l).add a).numSessions - 1)
    (readEdges I ((ofTrace l).add a) ((ofTrace l).nextId a.sid))
    (((ofTrace l).add a).toAbs.reads ((ofTrace l).nextId a.sid)).zipIdx fun r hr =>
      length_readEdges_le
        (writer_mem_of_mem_reads (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hr)))
  rw [List.length_zipIdx, hlen] at h
  rw [newEdges, hhist]
  exact ((List.length_filter_le _ _).trans
    (List.dedup_sublist ((lastWriterRule I).edges (ofTrace l) a)).length_le).trans h

/-- The bound on the number of added pairs (`length_newEdges_lastWriter_le`) for writer-first
inputs. -/
theorem length_newEdges_lastWriter_le_of_writerFirst (hw : Admissible.writerFirst (l ++ [a])) :
    (newEdges (lastWriterRule I) ((lastWriterChecker I M).run l).1 a).length ≤
      ((ofTrace (l ++ [a])).numSessions - 1) * a.txn.extReads.length :=
  length_newEdges_lastWriter_le hw.prefixResolved

/--
**The bound on the number of queries with the last eligible writers.** Let `l ++ [a]` satisfy
`prefixResolved`, and let `k` be the number of sessions after the arrival. The step makes at most
these queries:

* one query for the session edge, if the session has an earlier transaction;
* one query for each write-read edge;
* `2 * (k - 1)` queries for each external read of the new transaction.

The bound does not contain the search for the eligible writers.
-/
theorem stepQueries_lastWriterChecker_le (I : Level) (M : ReachImpl TxnId)
    (hw : Admissible.prefixResolved (l ++ [a])) :
    stepQueries (lastWriterRule I) M l a ≤
      (if (ofTrace l).session a.sid = [] then 0 else 1) +
      {u | (ofTrace (l ++ [a])).toAbs.wr u (newId l a)}.ncard +
      2 * (((ofTrace (l ++ [a])).numSessions - 1) * a.txn.extReads.length) := by
  rw [stepQueries_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (length_newEdges_lastWriter_le hw)) _

/-- **The bound on the number of queries** (`stepQueries_lastWriterChecker_le`) for writer-first
inputs. -/
theorem stepQueries_lastWriterChecker_le_of_writerFirst (I : Level) (M : ReachImpl TxnId)
    (hw : Admissible.writerFirst (l ++ [a])) :
    stepQueries (lastWriterRule I) M l a ≤
      (if (ofTrace l).session a.sid = [] then 0 else 1) +
      {u | (ofTrace (l ++ [a])).toAbs.wr u (newId l a)}.ncard +
      2 * (((ofTrace (l ++ [a])).numSessions - 1) * a.txn.extReads.length) :=
  stepQueries_lastWriterChecker_le I M hw.prefixResolved

end IsolationMonitoring.Incremental
