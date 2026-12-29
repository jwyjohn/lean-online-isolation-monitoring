module

public import IsolationMonitoring.Monitoring.WriterFirst
public import IsolationMonitoring.Checker.Convert
public import IsolationMonitoring.Complexity.Params
public import IsolationMonitoring.Database.System
public import IsolationMonitoring.Targets

/-!
# Histories of explicit lists of arrivals

A result about online checkers often gives an input as an explicit list of arrivals `l`. The
definitions of the framework speak about the history `History.ofTrace l` and its transaction
identifiers. The lemmas of this file change a statement about identifiers into a statement about
the arrivals of the list.

## Main statements

Identifiers and transactions:

* `History.mem_ofTrace_iff`: the identifiers of the history are the identifiers that the arrivals
  get.
* `History.txn_ofTrace_split`: the transaction of the identifier that an arrival gets.
* `History.txn_ofTrace_of_getElem?`: the transaction of an identifier from its session and its
  position.
* `History.forall_ids_ofTrace_iff`, `History.exists_mem_ofTrace_iff`: a quantifier over the
  identifiers is a quantifier over the arrivals.
* `History.so_ofTrace_split`, `History.exists_so_of_sublist`: two arrivals of one session give a
  pair of the session order.
* `History.session_zero`, `History.mem_iff_of_session_zero` and `History.txn_of_session_zero`
  give the identifiers and transactions when all arrivals use session 0.
* `History.exists_unused_session` gives a session index that no arrival uses.

Conditions on the history:

* `History.differentiated_ofTrace_iff`, `History.intConsistent_ofTrace_iff`,
  `History.readsResolved_ofTrace_iff`: the three conditions as conditions on the arrivals.
* `History.differentiated_ofTrace_concat_iff`, `History.intConsistent_ofTrace_concat_iff`,
  `History.readsResolved_ofTrace_concat_iff`: the three conditions after one more arrival.
* `History.differentiated_concat_of_not_writes` shows that an arrival with no write preserves
  differentiation.

The writer of a value:

* `NotFinal.Unwritten` excludes a last write of a given value for one key.
  `NotFinal.exists_unwritten` gives two such values when the value type is infinite.
* `History.exists_unused_value` also excludes external reads of the value on all keys.
* `History.writer?_ofTrace_isSome_iff`: a value has a writer if and only if an arrival has it as a
  last write.
* `Admissible.writer?_ofTrace_eq_none_iff` gives the condition for a value without a writer.
* `History.writer?_ofTrace_concat_isSome_iff`: the same condition after one more arrival.
* `History.writer?_ofTrace_split`: in a differentiated history, the writer of a value is the
  arrival whose last write has this value.
* `History.writer?_ofTrace_concat`: the writer of a value after one more arrival, if the new history
  is differentiated.
* `History.writer?_of_le`: if the full history is differentiated, the writer of a value in a prefix
  is its writer in the full history.

Verdicts:

* `AbsHistory.Sat.acyclic_rel`: if a history satisfies a level, then `so ∪ wr` is acyclic.
* `History.Sat.lastWrite_ne_of_mem_extReads`: if a differentiated history satisfies a level, no
  transaction has an external read of its own last write.
* `AbsHistory.not_sat_of_rc_cycle`, `History.not_sat_of_rc_cycle`: a sufficient condition for a
  violation of all levels. The second theorem needs a differentiated history.
* `History.not_sat_ofTrace_of_stale_read`: the same condition for two arrivals of one session and
  the external reads of a reader.
* `execAll_append`, `execAll_of_extReads_eq_nil`: the serial execution of two lists, and of
  internally consistent transactions with no external read.
* `History.sat_ser_of_exec`: a sufficient condition for Serializability. A serial database can run
  the arrivals of a differentiated history in an order that keeps each session order.
* `History.sat_ser_of_insert`: the case in which the last arrival moves to an earlier position.
* `SingleSession.exists_value_of_execAll` finds a key where two stores differ when only one
  store permits a serial execution of the suffix.

Assumptions about the input:

* `Targets.clean_iff`: an input is clean if and only if its history is differentiated and
  well-formed.
* `Targets.clean_readsResolved` gives a writer for each external read in a clean input.
* `Admissible.prefixResolved_iff`, `Admissible.writerFirst_iff`: the two assumptions as conditions
  on the arrivals.
* `Admissible.prefixResolved_concat_iff`, `Admissible.writerFirst_concat_iff`: the two assumptions
  after one more arrival.
* `Admissible.writerFirst_of_extReads_eq_nil`: a differentiated input of internally consistent
  transactions with no external read is writer-first.
* `Admissible.prefixResolved.of_prefix`, `Admissible.writerFirst.of_prefix`: each prefix of an
  input satisfies the same assumption.
* `Admissible.prefixResolved.clean`, `Admissible.writerFirst.clean`: an input of natural numbers
  that satisfies one of the two assumptions is clean.
* `Admissible.writerFirst.prefixResolved`: a writer-first input satisfies `prefixResolved`.
* `Admissible.writerFirst_iff_prefixResolved_and`: the difference between the two assumptions. In a
  writer-first input, no arrival has an external read of its own last write.
* `Admissible.prefixResolved.writerFirst_of_sat`: the two assumptions agree on the inputs whose
  history satisfies a level.
* `Admissible.prefixResolved_selfRead`, `Admissible.not_writerFirst_selfRead`: an input that
  satisfies only the weaker assumption.

The file also contains `Decidable` instances for `Admissible.prefixResolved`,
`Admissible.writerFirst`, and `Targets.Clean`. The test modules use them.
-/

@[expose] public section

namespace IsolationMonitoring

open Relation

/-! ### Abstract histories -/

/-- If a history satisfies a level, then `so ∪ wr` is acyclic. -/
theorem AbsHistory.Sat.acyclic_rel {τ κ : Type*} {H : AbsHistory τ κ} {I : Level}
    (h : H.Sat I) : Acyclic H.rel := by
  obtain ⟨co, hco⟩ := h
  have := hco.strictTotal
  exact acyclic_of_le_strictOrder (s := co) hco.rel_le

/--
Let `t₃` read from `t₂` and later read key `k` from `t₁`. Let `t₂` write `k`. If `so ∪ wr` has a
path from `t₁` to `t₂`, then the history violates each level.
-/
theorem AbsHistory.not_sat_of_rc_cycle {τ κ : Type*} {H : AbsHistory τ κ} {t₁ t₂ t₃ : τ}
    {k k' : κ} (hreads : [(k', t₂), (k, t₁)].Sublist (H.reads t₃)) (hw : H.Writes t₂ k)
    (hpath : TransGen H.rel t₁ t₂) (I : Level) : ¬ H.Sat I := by
  intro hsat
  obtain ⟨co, hco⟩ := hsat.mono (Level.rc_le I)
  have := hco.strictTotal
  have h₁₂ : co t₁ t₂ := by
    have h := TransGen.mono hco.rel_le _ _ hpath
    rwa [transGen_eq_self] at h
  have hne : t₂ ≠ t₁ := fun e => Std.Irrefl.irrefl (r := co) t₁ (e ▸ h₁₂)
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp hreads
  have h₀ : (H.reads t₃)[f 0]? = some (k', t₂) := by simpa using (hf 0).symm
  have h₁ : (H.reads t₃)[f 1]? = some (k, t₁) := by simpa using (hf 1).symm
  have hlt : f 0 < f 1 := f.lt_iff_lt.mpr Nat.zero_lt_one
  have h₂₁ : co t₂ t₁ := hco.ax t₃ (f 1) k t₁ t₂ h₁ hne hw ⟨f 0, hlt, by simp [h₀]⟩
  exact Std.Irrefl.irrefl (r := co) t₁ (IsTrans.trans _ _ _ h₁₂ h₂₁)

namespace History

section Ids

variable {κ ν : Type} {l l₁ l₂ l₃ : List (Arrival κ ν)} {a b : Arrival κ ν} {t : TxnId}

/-! ### Identifiers and transactions -/

/-- The identifier that an arrival gets is in the history. -/
theorem nextId_mem_ofTrace_split (l₁ l₂ : List (Arrival κ ν)) (a : Arrival κ ν) :
    (ofTrace l₁).nextId a.sid ∈ ofTrace (l₁ ++ a :: l₂) := by
  have h : ofTrace (l₁ ++ [a]) ≤ ofTrace (l₁ ++ a :: l₂) :=
    ofTrace_le_of_prefix ⟨l₂, by simp⟩
  refine mem_of_le h ?_
  rw [ofTrace_concat]
  exact mem_push.mpr (Or.inr rfl)

/-- The identifier that an arrival gets has the transaction of the arrival. -/
theorem txn_ofTrace_split (l₁ l₂ : List (Arrival κ ν)) (a : Arrival κ ν) :
    (ofTrace (l₁ ++ a :: l₂)).txn ((ofTrace l₁).nextId a.sid) = a.txn := by
  have h : ofTrace (l₁ ++ [a]) ≤ ofTrace (l₁ ++ a :: l₂) :=
    ofTrace_le_of_prefix ⟨l₂, by simp⟩
  have hm : (ofTrace l₁).nextId a.sid ∈ ofTrace (l₁ ++ [a]) := by
    rw [ofTrace_concat]
    exact mem_push.mpr (Or.inr rfl)
  rw [txn_of_le h hm, ofTrace_concat]
  exact txn_push_nextId _ _ _

/-- The identifiers of the history are the identifiers that the arrivals get. -/
theorem mem_ofTrace_iff :
    t ∈ ofTrace l ↔ ∃ l₁ a l₂, l = l₁ ++ a :: l₂ ∧ t = (ofTrace l₁).nextId a.sid := by
  constructor
  · induction l using List.reverseRecOn with
    | nil => exact fun h => absurd h (notMem_empty t)
    | append_singleton l a ih =>
      intro h
      rw [ofTrace_concat] at h
      rcases mem_push.mp h with h | h
      · obtain ⟨l₁, b, l₂, rfl, ht⟩ := ih h
        exact ⟨l₁, b, l₂ ++ [a], by simp, ht⟩
      · exact ⟨l, a, [], rfl, h⟩
  · rintro ⟨l₁, a, l₂, rfl, rfl⟩
    exact nextId_mem_ofTrace_split l₁ l₂ a

/-- Each identifier of the history comes from an arrival of its session. -/
theorem exists_arrival_of_mem_ofTrace (h : t ∈ ofTrace l) :
    ∃ a ∈ l, a.sid = t.sid ∧ (ofTrace l).txn t = a.txn := by
  obtain ⟨l₁, a, l₂, rfl, rfl⟩ := mem_ofTrace_iff.mp h
  exact ⟨a, by simp, rfl, txn_ofTrace_split l₁ l₂ a⟩

/-- Each arrival gives an identifier of its session. -/
theorem exists_mem_ofTrace_of_mem (h : a ∈ l) :
    ∃ t ∈ ofTrace l, t.sid = a.sid ∧ (ofTrace l).txn t = a.txn := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h
  exact ⟨_, nextId_mem_ofTrace_split l₁ l₂ a, rfl, txn_ofTrace_split l₁ l₂ a⟩

/-- A property of all transactions of the history is a property of all arrivals. -/
theorem forall_ids_ofTrace_iff {P : Txn κ ν → Prop} :
    (∀ t ∈ (ofTrace l).ids, P ((ofTrace l).txn t)) ↔ ∀ a ∈ l, P a.txn := by
  constructor
  · intro h a ha
    obtain ⟨t, ht, -, htx⟩ := exists_mem_ofTrace_of_mem ha
    exact htx ▸ h t (mem_ids.mpr ht)
  · intro h t ht
    obtain ⟨a, ha, -, htx⟩ := exists_arrival_of_mem_ofTrace (mem_ids.mp ht)
    exact htx ▸ h a ha

/-- The history has a transaction with the property `P` if and only if an arrival has it. -/
theorem exists_mem_ofTrace_iff {P : Txn κ ν → Prop} :
    (∃ t ∈ ofTrace l, P ((ofTrace l).txn t)) ↔ ∃ a ∈ l, P a.txn := by
  constructor
  · rintro ⟨t, ht, hP⟩
    obtain ⟨a, ha, -, htx⟩ := exists_arrival_of_mem_ofTrace ht
    exact ⟨a, ha, htx ▸ hP⟩
  · rintro ⟨a, ha, hP⟩
    obtain ⟨t, ht, -, htx⟩ := exists_mem_ofTrace_of_mem ha
    exact ⟨t, ht, htx ▸ hP⟩

/-! ### Session order -/

/-- Two arrivals of one session are in the session order. -/
theorem so_ofTrace_split (h : a.sid = b.sid) :
    (ofTrace (l₁ ++ a :: l₂ ++ b :: l₃)).so ((ofTrace l₁).nextId a.sid)
      ((ofTrace (l₁ ++ a :: l₂)).nextId b.sid) := by
  refine ⟨h, ?_, nextId_mem_ofTrace_split _ _ _⟩
  have hm := nextId_mem_ofTrace_split l₁ l₂ a
  change ((ofTrace l₁).session a.sid).length < ((ofTrace (l₁ ++ a :: l₂)).session b.sid).length
  rw [← h]
  exact hm

/--
If `a` arrives before `b` in the same session, the history has two identifiers in the session
order with the transactions of `a` and `b`.
-/
theorem exists_so_of_sublist (hab : [a, b].Sublist l) (h : a.sid = b.sid) :
    ∃ t t', (ofTrace l).so t t' ∧ (ofTrace l).txn t = a.txn ∧ (ofTrace l).txn t' = b.txn := by
  obtain ⟨r₁, r₂, rfl, h₁, h₂⟩ := List.cons_sublist_iff.mp hab
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h₁
  obtain ⟨l₃, l₄, rfl⟩ := List.append_of_mem (List.singleton_sublist.mp h₂)
  have e : l₁ ++ a :: l₂ ++ (l₃ ++ b :: l₄) = l₁ ++ a :: (l₂ ++ l₃) ++ b :: l₄ := by simp
  rw [e]
  refine ⟨_, _, so_ofTrace_split h, ?_, txn_ofTrace_split _ _ _⟩
  have e' : l₁ ++ a :: (l₂ ++ l₃) ++ b :: l₄ = l₁ ++ a :: (l₂ ++ l₃ ++ b :: l₄) := by simp
  rw [e']
  exact txn_ofTrace_split _ _ _

/-- The transaction with position `t.idx` in the arrivals of session `t.sid`. -/
theorem txn_ofTrace_of_getElem? (h : (l.filter fun x => x.sid = t.sid)[t.idx]? = some a) :
    t ∈ ofTrace l ∧ (ofTrace l).txn t = a.txn := by
  constructor
  · rw [mem_def, session_ofTrace, List.length_map]
    exact (List.getElem?_eq_some_iff.mp h).1
  · simp [txn, session_ofTrace, List.getD_eq_getElem?_getD, h]

/-- For each input, a session index exists that no arrival uses. -/
theorem exists_unused_session (l : List (Arrival κ ν)) :
    ∃ s, ∀ a ∈ l, a.sid ≠ s := by
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (l.map Arrival.sid).toFinset
  refine ⟨s, fun a ha e => hs ?_⟩
  rw [List.mem_toFinset]
  exact List.mem_map.mpr ⟨a, ha, e⟩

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

end Ids

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {H : History κ ν}
  {l l' l₁ l₂ l₃ : List (Arrival κ ν)} {a b r : Arrival κ ν} {t t₁ t₂ t₃ : TxnId} {k k' : κ}
  {v v' : ν}

/-! ### Assumptions about the input -/

omit [DecidableEq ν] in
/--
The history is differentiated if and only if two different arrivals do not have the same last
write of a key.
-/
theorem differentiated_ofTrace_iff :
    (ofTrace l).Differentiated ↔
      l.Pairwise fun a b => ∀ k v, a.txn.lastWrite k = some v → b.txn.lastWrite k ≠ some v := by
  have hmap : (idsFrom ∅ l).map (ofTrace l).txn = l.map Arrival.txn := map_txn_idsFrom ∅ l
  have hmem : ∀ {t}, t ∈ idsFrom ∅ l ↔ t ∈ (ofTrace l).ids := by
    intro t
    rw [mem_ids, ofTrace, mem_foldl_add]
    simp
  let R : Txn κ ν → Txn κ ν → Prop := fun S T =>
    ∀ k v, S.lastWrite k = some v → T.lastWrite k ≠ some v
  have hsymm : ∀ S T, R S T → R T S := fun S T h k v hT hS => h k v hS hT
  have h₁ : (l.Pairwise fun a b => R a.txn b.txn) ↔
      (idsFrom ∅ l).Pairwise fun t t' => R ((ofTrace l).txn t) ((ofTrace l).txn t') := by
    rw [← List.pairwise_map (f := Arrival.txn) (R := R), ← hmap, List.pairwise_map]
  refine Iff.trans ?_ h₁.symm
  constructor
  · intro hd
    refine List.Nodup.pairwise_of_forall_ne (nodup_idsFrom ∅ l) fun t ht t' ht' hne k v hv hv' => ?_
    exact hd t (hmem.mp ht) t' (hmem.mp ht') hne k (Txn.writes_of_lastWrite hv) (hv.trans hv'.symm)
  · intro hp t ht t' ht' hne k hk heq
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hk)
    have : Std.Symm fun t t' => R ((ofTrace l).txn t) ((ofTrace l).txn t') :=
      ⟨fun _ _ h => hsymm _ _ h⟩
    exact hp.forall (hmem.mpr ht) (hmem.mpr ht') hne k v hv (heq ▸ hv)

/-- The history is internally consistent if and only if each arrival is. -/
theorem intConsistent_ofTrace_iff :
    (ofTrace l).IntConsistent ↔ ∀ a ∈ l, a.txn.IntConsistent :=
  forall_ids_ofTrace_iff

/-- A value has a writer if and only if a transaction of the history has it as a last write. -/
theorem writer?_isSome_iff :
    (H.writer? k v).isSome ↔ ∃ t ∈ H, (H.txn t).lastWrite k = some v := by
  simp [writer?, List.find?_isSome]

/-- A value has a writer if and only if an arrival has it as a last write. -/
theorem writer?_ofTrace_isSome_iff :
    ((ofTrace l).writer? k v).isSome ↔ ∃ b ∈ l, b.txn.lastWrite k = some v :=
  writer?_isSome_iff.trans (exists_mem_ofTrace_iff (P := fun T => T.lastWrite k = some v))

/-- Each external read has a writer if and only if its value is the last write of that key in some
arrival. -/
theorem readsResolved_ofTrace_iff :
    (ofTrace l).ReadsResolved ↔
      ∀ a ∈ l, ∀ kv ∈ a.txn.extReads, ∃ b ∈ l, b.txn.lastWrite kv.1 = some kv.2 := by
  simp only [ReadsResolved, writer?_ofTrace_isSome_iff]
  exact forall_ids_ofTrace_iff
    (P := fun T => ∀ kv ∈ T.extReads, ∃ b ∈ l, b.txn.lastWrite kv.1 = some kv.2)

/-! ### The writer of a value -/

/-- In a differentiated history, the writer of a value is the arrival with this last write. -/
theorem writer?_ofTrace_split (hd : (ofTrace (l₁ ++ a :: l₂)).Differentiated)
    (h : a.txn.lastWrite k = some v) :
    (ofTrace (l₁ ++ a :: l₂)).writer? k v = some ((ofTrace l₁).nextId a.sid) :=
  (writer?_eq_some_iff hd).mpr
    ⟨nextId_mem_ofTrace_split l₁ l₂ a, by rw [txn_ofTrace_split]; exact h⟩

/-- The writer of a value in a prefix is the writer of the value in the full history. The full
history must be differentiated. -/
theorem writer?_of_le {H₁ H₂ : History κ ν} (h : H₁ ≤ H₂) (hd : H₂.Differentiated)
    (hw : H₁.writer? k v = some t) : H₂.writer? k v = some t := by
  have ht := mem_of_writer? hw
  refine (writer?_eq_some_iff hd).mpr ⟨mem_of_le h ht, ?_⟩
  rw [txn_of_le h ht]
  exact lastWrite_of_writer? hw

/-! ### One more arrival -/

omit [DecidableEq ν] in
/--
The history with one more arrival `a` is differentiated if and only if two conditions hold. The
old history is differentiated, and no old arrival has a last write in common with `a`.
-/
theorem differentiated_ofTrace_concat_iff :
    (ofTrace (l ++ [a])).Differentiated ↔ (ofTrace l).Differentiated ∧
      ∀ b ∈ l, ∀ k v, b.txn.lastWrite k = some v → a.txn.lastWrite k ≠ some v := by
  simp only [differentiated_ofTrace_iff, List.pairwise_append, List.pairwise_singleton,
    List.forall_mem_singleton, true_and]

omit [DecidableEq ν] in
/-- An arrival with no write keeps the history differentiated. -/
theorem differentiated_concat_of_not_writes (hd : (ofTrace l).Differentiated)
    (hw : ∀ k, ¬ a.txn.Writes k) : (ofTrace (l ++ [a])).Differentiated :=
  differentiated_ofTrace_concat_iff.mpr
    ⟨hd, fun _ _ k _ _ h => hw k (Txn.writes_of_lastWrite h)⟩

/-- The history with one more arrival `a` is internally consistent if and only if the old history
and `a` are internally consistent. -/
theorem intConsistent_ofTrace_concat_iff :
    (ofTrace (l ++ [a])).IntConsistent ↔ (ofTrace l).IntConsistent ∧ a.txn.IntConsistent := by
  simp only [intConsistent_ofTrace_iff, List.forall_mem_append, List.forall_mem_singleton]

/-- After one more arrival `a`, a value has a writer in exactly two cases. It had a writer before,
or it is the last write of the key in `a`. -/
theorem writer?_ofTrace_concat_isSome_iff :
    ((ofTrace (l ++ [a])).writer? k v).isSome ↔
      ((ofTrace l).writer? k v).isSome ∨ a.txn.lastWrite k = some v := by
  simp only [writer?_ofTrace_isSome_iff, List.mem_append, List.mem_singleton, or_and_right,
    exists_or, exists_eq_left]

/--
Let the external reads of the old history have writers. After one more arrival `a`, all external
reads have writers if and only if the external reads of `a` have writers in the new history.
-/
theorem readsResolved_ofTrace_concat_iff (h : (ofTrace l).ReadsResolved) :
    (ofTrace (l ++ [a])).ReadsResolved ↔
      ∀ kv ∈ a.txn.extReads, ((ofTrace (l ++ [a])).writer? kv.1 kv.2).isSome := by
  rw [readsResolved_ofTrace_iff, List.forall_mem_append, List.forall_mem_singleton]
  simp only [writer?_ofTrace_isSome_iff]
  refine and_iff_right fun b hb kv hkv => ?_
  obtain ⟨c, hc, hcv⟩ := readsResolved_ofTrace_iff.mp h b hb kv hkv
  exact ⟨c, List.mem_append_left _ hc, hcv⟩

/--
The writer of a value after one more arrival `a`. It is `a` if the value is a last write of `a`.
If not, it is the writer in the old history. The new history must be differentiated.
-/
theorem writer?_ofTrace_concat (hd : (ofTrace (l ++ [a])).Differentiated) (k : κ) (v : ν) :
    (ofTrace (l ++ [a])).writer? k v =
      if a.txn.lastWrite k = some v then some ((ofTrace l).nextId a.sid)
      else (ofTrace l).writer? k v := by
  split
  · rename_i h
    exact writer?_ofTrace_split hd h
  · rename_i h
    cases hw : (ofTrace l).writer? k v with
    | some t => exact writer?_of_le (ofTrace_le_of_prefix (List.prefix_append _ _)) hd hw
    | none =>
      rw [← Option.not_isSome_iff_eq_none, writer?_ofTrace_concat_isSome_iff, hw]
      simpa using h

/-! ### Violations -/

/-- If a differentiated history satisfies a level, then no transaction has an external read of its
own last write. -/
theorem Sat.lastWrite_ne_of_mem_extReads {I : Level} (hs : H ⊨ I) (hd : H.Differentiated)
    (ht : t ∈ H) (hr : (k, v) ∈ (H.txn t).extReads) : (H.txn t).lastWrite k ≠ some v := by
  intro hw
  have hmem : (k, t) ∈ H.toAbs.reads t :=
    mem_toAbs_reads.mpr ⟨v, hr, (writer?_eq_some_iff hd).mpr ⟨ht, hw⟩⟩
  exact Acyclic.irrefl' (AbsHistory.Sat.acyclic_rel hs) t (Or.inr (AbsHistory.wrK.wr hmem))

/--
Let the history be differentiated. In its external reads, let `t₃` read a last write of `t₂` and
later read the last write of key `k` of `t₁`. Let `t₂` write `k`. If `so ∪ wr` has a path from `t₁`
to `t₂`, then the history violates each level.
-/
theorem not_sat_of_rc_cycle (hd : H.Differentiated)
    (hreads : [(k', v'), (k, v)].Sublist (H.txn t₃).extReads) (h₁ : t₁ ∈ H)
    (hv : (H.txn t₁).lastWrite k = some v) (h₂ : t₂ ∈ H)
    (hv' : (H.txn t₂).lastWrite k' = some v') (hw : (H.txn t₂).Writes k)
    (hpath : TransGen H.toAbs.rel t₁ t₂) (I : Level) : ¬ H ⊨ I := by
  refine AbsHistory.not_sat_of_rc_cycle (H := H.toAbs) (t₃ := t₃) (k := k) (k' := k') ?_ hw
    hpath I
  have h := hreads.filterMap H.resolve
  have e₁ : H.resolve (k, v) = some (k, t₁) := by
    simp [resolve, (writer?_eq_some_iff hd).mpr ⟨h₁, hv⟩]
  have e₂ : H.resolve (k', v') = some (k', t₂) := by
    simp [resolve, (writer?_eq_some_iff hd).mpr ⟨h₂, hv'⟩]
  simpa [toAbs_reads, e₁, e₂] using h

/--
**A stale read.** Let the history be differentiated. Let `a` arrive before `b` in the same session.
In its external reads, let the arrival `r` read a last write of `b` and later read the last write of
key `k` of `a`. If `b` also writes `k`, then the history violates each level.
-/
theorem not_sat_ofTrace_of_stale_read (hd : (ofTrace l).Differentiated)
    (hab : [a, b].Sublist l) (hsid : a.sid = b.sid) (hr : r ∈ l)
    (hreads : [(k', v'), (k, v)].Sublist r.txn.extReads) (ha : a.txn.lastWrite k = some v)
    (hb : b.txn.lastWrite k' = some v') (hw : b.txn.Writes k) (I : Level) :
    ¬ ofTrace l ⊨ I := by
  obtain ⟨t₁, t₂, hso, e₁, e₂⟩ := exists_so_of_sublist hab hsid
  obtain ⟨t₃, -, -, e₃⟩ := exists_mem_ofTrace_of_mem hr
  exact not_sat_of_rc_cycle hd (e₃ ▸ hreads) hso.mem_left (e₁ ▸ ha) hso.mem_right (e₂ ▸ hb)
    (e₂ ▸ hw) (TransGen.single (Or.inl hso)) I

/-! ### Serial executions -/

/--
Let the history of `l` be differentiated. Let `l'` contain the arrivals of `l` in an order that
keeps the order in each session. If a serial database can run `l'`, then the history of `l`
satisfies Serializability.
-/
theorem sat_ser_of_exec (hs : ∀ s, (l.filter fun a => a.sid = s) = l'.filter fun a => a.sid = s)
    (hd : (ofTrace l).Differentiated)
    (hex : (execAll Store.empty (l'.map Arrival.txn)).isSome) : ofTrace l ⊨ .ser := by
  have h₁ : ofTrace l ≤ ofTrace l' := fun s => by rw [session_ofTrace, session_ofTrace, hs s]
  have h₂ : ofTrace l' ≤ ofTrace l := fun s => by rw [session_ofTrace, session_ofTrace, hs s]
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hex
  exact (sat_congr h₁ h₂ (hd.of_le h₂)).mpr
    (serialDb_provides_ser l' ⟨σ, serialDb_mtr_iff.mpr hσ⟩ (hd.of_le h₂)).2

omit [DecidableEq ν] in
/-- With infinitely many values, some value differs from `v` and occurs in no external read
or last write. A transaction can write the value and then overwrite it. -/
theorem exists_unused_value [Infinite ν] (l : List (Arrival κ ν)) (v : ν) :
    ∃ c, c ≠ v ∧ ∀ a ∈ l, ∀ k, (k, c) ∉ a.txn.extReads ∧ a.txn.lastWrite k ≠ some c := by
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (v :: l.flatMap fun a =>
    a.txn.extReads.map Prod.snd ++ a.txn.writeKeys.filterMap a.txn.lastWrite).toFinset
  simp only [List.mem_toFinset, List.mem_cons, List.mem_flatMap, List.mem_append, List.mem_map,
    List.mem_filterMap, not_or, not_exists, not_and] at hc
  exact ⟨c, hc.1, fun a ha k => ⟨fun h => (hc.2 a ha).1 (k, c) h rfl,
    fun h => (hc.2 a ha).2 k (Txn.writes_of_lastWrite h) h⟩⟩

end History

namespace NotFinal

open History

variable {κ ν : Type} [DecidableEq κ] {l : List (Arrival κ ν)}

/-- No transaction of `H` has the value `v` as its last write of key `k`. -/
def Unwritten (H : History κ ν) (k : κ) (v : ν) : Prop :=
  ∀ t ∈ H, (H.txn t).lastWrite k ≠ some v

/-- A value is unwritten if and only if no arrival has it as its last write of the key. -/
theorem unwritten_ofTrace_iff {k : κ} {v : ν} :
    Unwritten (ofTrace l) k v ↔ ∀ c ∈ l, c.txn.lastWrite k ≠ some v := by
  simpa only [Unwritten, mem_ids] using
    forall_ids_ofTrace_iff (P := fun T => T.lastWrite k ≠ some v)

/-- If the value type is infinite, two different values are unwritten for each key. -/
theorem exists_unwritten [Infinite ν] (H : History κ ν) (k : κ) :
    ∃ a b : ν, a ≠ b ∧ Unwritten H k a ∧ Unwritten H k b := by
  classical
  let used : Finset ν := (H.ids.filterMap fun t => (H.txn t).lastWrite k).toFinset
  have key : ∀ v, v ∉ used → Unwritten H k v := by
    intro v hv t ht heq
    exact hv (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨t, mem_ids.mpr ht, heq⟩))
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset used
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert a used)
  rw [Finset.mem_insert, not_or] at hb
  exact ⟨a, b, fun h => hb.1 h.symm, key a ha, key b hb.2⟩

end NotFinal

/-- A serial execution of two lists is a serial execution of the first and then of the second. -/
theorem execAll_append {κ ν : Type} [DecidableEq κ] [DecidableEq ν] (σ : Store κ ν)
    (L₁ L₂ : List (Txn κ ν)) :
    execAll σ (L₁ ++ L₂) = (execAll σ L₁).bind fun σ' => execAll σ' L₂ := by
  induction L₁ generalizing σ with
  | nil => rfl
  | cons T L₁ ih => simp only [List.cons_append, execAll, ih, Option.bind_assoc]

/--
Let each transaction be internally consistent and have no external read. Then a serial execution
is possible from each store.
-/
theorem execAll_of_extReads_eq_nil {κ ν : Type} [DecidableEq κ] [DecidableEq ν] (σ : Store κ ν)
    (L : List (Txn κ ν)) (h : ∀ T ∈ L, T.IntConsistent ∧ T.extReads = []) :
    execAll σ L = some (applyAll σ L) := by
  induction L generalizing σ with
  | nil => rfl
  | cons T L ih =>
    obtain ⟨h₁, h₂⟩ := h T List.mem_cons_self
    have he : T.exec σ = some (T.apply σ) := Txn.exec_eq_some_iff.mpr ⟨h₁, by simp [h₂], rfl⟩
    simp only [execAll, he, Option.bind_some]
    exact ih _ fun T' hT' => h T' (List.mem_cons_of_mem _ hT')

open scoped History in
/--
Let the history of `l₁ ++ l₂ ++ [r]` be differentiated, and let each transaction be internally
consistent. Let the transactions of `l₁` and `l₂` have no external read. Let no arrival of `l₂` be
in the session of `r`. If the external reads of `r` return the values of the store after `l₁`,
then the history satisfies Serializability.
-/
theorem History.sat_ser_of_insert {κ ν : Type} [DecidableEq κ] [DecidableEq ν]
    {l₁ l₂ : List (Arrival κ ν)} {r : Arrival κ ν}
    (hd : (ofTrace (l₁ ++ l₂ ++ [r])).Differentiated)
    (hl : ∀ a ∈ l₁ ++ l₂, a.txn.IntConsistent ∧ a.txn.extReads = [])
    (hsid : ∀ a ∈ l₂, a.sid ≠ r.sid) (hr : r.txn.IntConsistent)
    (hreads : ∀ kv ∈ r.txn.extReads,
      applyAll Store.empty (l₁.map Arrival.txn) kv.1 = some kv.2) :
    ofTrace (l₁ ++ l₂ ++ [r]) ⊨ .ser := by
  refine sat_ser_of_exec (l' := l₁ ++ r :: l₂) (fun s => ?_) hd ?_
  · by_cases h : r.sid = s
    · have h₂ : (l₂.filter fun a => a.sid = s) = [] :=
        List.filter_eq_nil_iff.mpr fun a ha => by simpa [← h] using hsid a ha
      simp [h, h₂]
    · simp [h]
  · have h₁ : ∀ T ∈ l₁.map Arrival.txn, T.IntConsistent ∧ T.extReads = [] := by
      intro T hT
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hT
      exact hl a (List.mem_append_left _ ha)
    have h₂ : ∀ T ∈ l₂.map Arrival.txn, T.IntConsistent ∧ T.extReads = [] := by
      intro T hT
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hT
      exact hl a (List.mem_append_right _ ha)
    rw [List.map_append, List.map_cons, execAll_append, execAll_of_extReads_eq_nil _ _ h₁,
      Option.bind_some, execAll_cons_isSome]
    refine ⟨hr, hreads, ?_⟩
    rw [execAll_of_extReads_eq_nil _ _ h₂]
    rfl

namespace SingleSession

open History

variable {K : ℕ} {l₁ l₂ w : List (Arrival ℕ ℕ)} {σ₁ σ₂ : Store ℕ ℕ}

/--
Let `l₁` give the store `σ₁`. A suffix with keys below `K` can run from `σ₁` and fails from `σ₂`.
Let the first extended history be differentiated. Let all external reads of the second extended
history have writers. Some key below `K` then has a value in `σ₁` that it does not have in `σ₂`.
The input `l₂` writes that value to the key.
-/
theorem exists_value_of_execAll (hd : (ofTrace (l₁ ++ w)).Differentiated)
    (hr : (ofTrace (l₂ ++ w)).ReadsResolved) (hk : KeysBelow K w)
    (h₁ : execAll Store.empty (l₁.map Arrival.txn) = some σ₁)
    (hw₁ : (execAll σ₁ (w.map Arrival.txn)).isSome)
    (hw₂ : ¬ (execAll σ₂ (w.map Arrival.txn)).isSome) :
    ∃ k < K, ∃ v, σ₁ k = some v ∧ σ₂ k ≠ some v ∧ Op.write k v ∈ inputOps l₂ := by
  rw [execAll_map_isSome_iff] at hw₁ hw₂
  obtain ⟨p₁, a, p₂, hsplit, hfail⟩ : ∃ p₁ a p₂, w = p₁ ++ a :: p₂ ∧ ¬ (a.txn.IntConsistent ∧
      ∀ kv ∈ a.txn.extReads, applyAll σ₂ (p₁.map Arrival.txn) kv.1 = some kv.2) := by
    by_contra hno
    exact hw₂ fun p₁ a p₂ hsplit => by_contra fun hf => hno ⟨p₁, a, p₂, hsplit, hf⟩
  obtain ⟨hic, hreads⟩ := hw₁ p₁ a p₂ hsplit
  obtain ⟨⟨k, v⟩, hkv, hne⟩ : ∃ kv ∈ a.txn.extReads,
      applyAll σ₂ (p₁.map Arrival.txn) kv.1 ≠ some kv.2 := by
    by_contra hno
    exact hfail ⟨hic, fun kv hkv => by_contra fun hf => hno ⟨kv, hkv, hf⟩⟩
  have heq := hreads (k, v) hkv
  have haw : a ∈ w := by rw [hsplit]; simp
  simp only at heq hne
  rw [applyAll_eq_or] at heq hne
  have hσ : σ₁ k = some v ∧ σ₂ k ≠ some v := by
    cases hX : applyAll Store.empty (p₁.map Arrival.txn) k with
    | none =>
      rw [hX, Option.none_or] at heq hne
      exact ⟨heq, hne⟩
    | some x =>
      rw [hX, Option.some_or] at heq hne
      exact absurd heq hne
  refine ⟨k, hk a haw _ (Txn.mem_ops_of_mem_extReads hkv), v, hσ.1, hσ.2, ?_⟩
  obtain ⟨x, hx, hxv⟩ :=
    readsResolved_ofTrace_iff.mp hr a (List.mem_append_right l₂ haw) (k, v) hkv
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_flatMap.mpr ⟨x, hx, Txn.mem_ops_of_lastWrite hxv⟩
  · exfalso
    have hσ₁ := hσ.1
    rw [eq_applyAll_of_execAll h₁] at hσ₁
    obtain ⟨q₁, y, q₂, hq, hyv, -⟩ := exists_split_of_applyAll Arrival.txn l₁ hσ₁
    have hy : y ∈ l₁ := by rw [hq]; simp
    exact (List.pairwise_append.mp (differentiated_ofTrace_iff.mp hd)).2.2 y hy x hx k v hyv hxv

end SingleSession

/-! ### Clean inputs and writer-first inputs -/

/-- An input is clean if and only if its history is differentiated and well-formed. -/
theorem Targets.clean_iff {l : List (Arrival ℕ ℕ)} :
    Targets.Clean l ↔ (History.ofTrace l).Differentiated ∧ (History.ofTrace l).WellFormed := by
  constructor
  · rintro ⟨⟨S, rfl, hs, hd⟩, hc⟩
    exact ⟨hd, hc, hs.readsResolved⟩
  · rintro ⟨hd, hc, hr⟩
    refine ⟨⟨[l], by simp [Stream.trace], fun S' hS' => ?_, ?_⟩, hc⟩
    · rcases List.prefix_concat_iff.mp (show S' <+: [] ++ [l] from hS') with rfl | hS'
      · simpa [Stream.history, Stream.trace] using hr
      · rw [List.prefix_nil.mp hS']
        intro t ht
        exact absurd (History.mem_ids.mp ht) (History.notMem_empty t)
    · simpa [Stream.history, Stream.trace] using hd

/-- Each external read of a clean input has a writer. -/
theorem Targets.clean_readsResolved {l : List (Arrival ℕ ℕ)} (h : Targets.Clean l) :
    (History.ofTrace l).ReadsResolved := (Targets.clean_iff.mp h).2.2

/-- `Targets.Clean l` is decidable. The test modules use this instance in `#guard`. -/
instance (l : List (Arrival ℕ ℕ)) : Decidable (Targets.Clean l) :=
  decidable_of_iff _ Targets.clean_iff.symm

namespace Admissible

open History

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {l l₁ l₂ : List (Arrival κ ν)}
  {a : Arrival κ ν}

/-- A value has no writer if and only if no arrival has it as a last write. -/
theorem writer?_ofTrace_eq_none_iff {k : κ} {v : ν} :
    (ofTrace l).writer? k v = none ↔ ∀ b ∈ l, b.txn.lastWrite k ≠ some v := by
  rw [← Option.not_isSome_iff_eq_none, writer?_ofTrace_isSome_iff]
  simp

/-! ### Inputs that satisfy `prefixResolved` -/

/--
The description of `prefixResolved` by arrivals. An input satisfies `prefixResolved` if and only if
three conditions hold:

* Two different arrivals do not have the same last write of a key.
* Each arrival is internally consistent.
* For each external read of an arrival `a`, the value is the last write of that key in `a` or in an
  earlier arrival.
-/
theorem prefixResolved_iff :
    prefixResolved l ↔
      (l.Pairwise fun a b => ∀ k v, a.txn.lastWrite k = some v → b.txn.lastWrite k ≠ some v) ∧
        (∀ a ∈ l, a.txn.IntConsistent) ∧
          ∀ l₁ a l₂, l = l₁ ++ a :: l₂ → ∀ kv ∈ a.txn.extReads,
            ∃ b ∈ l₁ ++ [a], b.txn.lastWrite kv.1 = some kv.2 := by
  rw [prefixResolved, differentiated_ofTrace_iff, intConsistent_ofTrace_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro h l₁ a l₂ rfl kv hkv
    exact readsResolved_ofTrace_iff.mp (h (l₁ ++ [a]) ⟨l₂, by simp⟩) a (by simp) kv hkv
  · rintro h p ⟨q, rfl⟩
    refine readsResolved_ofTrace_iff.mpr fun a ha kv hkv => ?_
    obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem ha
    obtain ⟨b, hb, hbv⟩ := h p₁ a (p₂ ++ q) (by simp) kv hkv
    refine ⟨b, ?_, hbv⟩
    rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_left _ hb
    · rw [List.mem_singleton.mp hb]
      simp

/-- The history of an input that satisfies `prefixResolved` is differentiated. -/
theorem prefixResolved.differentiated (h : prefixResolved l) : (ofTrace l).Differentiated := h.1

/-- The history of an input that satisfies `prefixResolved` is internally consistent. -/
theorem prefixResolved.intConsistent (h : prefixResolved l) : (ofTrace l).IntConsistent := h.2.1

/-- If an input satisfies `prefixResolved`, then each external read of its history has a writer. -/
theorem prefixResolved.readsResolved (h : prefixResolved l) : (ofTrace l).ReadsResolved :=
  h.2.2 l (List.prefix_refl l)

/-- The history of an input that satisfies `prefixResolved` is well-formed. -/
theorem prefixResolved.wellFormed (h : prefixResolved l) : (ofTrace l).WellFormed :=
  ⟨h.intConsistent, h.readsResolved⟩

/-- If an input satisfies `prefixResolved`, then each prefix of the input satisfies it. -/
theorem prefixResolved.of_prefix (h : prefixResolved l₂) (hp : l₁ <+: l₂) : prefixResolved l₁ :=
  ⟨h.1.of_le (ofTrace_le_of_prefix hp), h.2.1.of_le (ofTrace_le_of_prefix hp),
    fun p hp' => h.2.2 p (hp'.trans hp)⟩

/-- An input of natural numbers that satisfies `prefixResolved` is clean. -/
theorem prefixResolved.clean {l : List (Arrival ℕ ℕ)} (h : prefixResolved l) : Targets.Clean l :=
  Targets.clean_iff.mpr ⟨h.differentiated, h.wellFormed⟩

/-- The empty input satisfies `prefixResolved`. -/
theorem prefixResolved_nil : prefixResolved ([] : List (Arrival κ ν)) :=
  prefixResolved_iff.mpr ⟨List.Pairwise.nil, by simp, by simp⟩

/--
One more arrival `a` keeps `prefixResolved` if and only if three conditions hold. The new history
is differentiated, and `a` is internally consistent. Each external read of `a` has a writer in
the new history.
-/
theorem prefixResolved_concat_iff :
    prefixResolved (l ++ [a]) ↔ prefixResolved l ∧ (ofTrace (l ++ [a])).Differentiated ∧
      a.txn.IntConsistent ∧
        ∀ kv ∈ a.txn.extReads, ((ofTrace (l ++ [a])).writer? kv.1 kv.2).isSome := by
  constructor
  · intro h
    have hl := h.of_prefix (List.prefix_append l [a])
    exact ⟨hl, h.1, (intConsistent_ofTrace_concat_iff.mp h.2.1).2,
      (readsResolved_ofTrace_concat_iff hl.readsResolved).mp h.readsResolved⟩
  · rintro ⟨h, hd, hc, hr⟩
    refine ⟨hd, intConsistent_ofTrace_concat_iff.mpr ⟨h.2.1, hc⟩, fun p hp => ?_⟩
    rcases List.prefix_concat_iff.mp hp with rfl | hp
    · exact (readsResolved_ofTrace_concat_iff h.readsResolved).mpr hr
    · exact h.2.2 p hp

/-! ### Writer-first inputs -/

/--
The description of `writerFirst` by arrivals. An input is writer-first if and only if three
conditions hold:

* Two different arrivals do not have the same last write of a key.
* Each arrival is internally consistent.
* For each external read of an arrival, the value is the last write of that key in an earlier
  arrival.
-/
theorem writerFirst_iff :
    writerFirst l ↔
      (l.Pairwise fun a b => ∀ k v, a.txn.lastWrite k = some v → b.txn.lastWrite k ≠ some v) ∧
        (∀ a ∈ l, a.txn.IntConsistent) ∧
          ∀ l₁ a l₂, l = l₁ ++ a :: l₂ → ∀ kv ∈ a.txn.extReads,
            ∃ b ∈ l₁, b.txn.lastWrite kv.1 = some kv.2 := by
  rw [writerFirst, differentiated_ofTrace_iff, intConsistent_ofTrace_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro h l₁ a l₂ rfl kv hkv
    exact writer?_ofTrace_isSome_iff.mp (h l₁ a ⟨l₂, by simp⟩ kv hkv)
  · rintro h p a ⟨q, rfl⟩ kv hkv
    exact writer?_ofTrace_isSome_iff.mpr (h p a q (by simp) kv hkv)

/-- A writer-first input satisfies `prefixResolved`. Thus, in each prefix of the input, each
external read of the prefix has a writer. -/
theorem writerFirst.prefixResolved (h : writerFirst l) : prefixResolved l := by
  obtain ⟨h₁, h₂, h₃⟩ := writerFirst_iff.mp h
  refine prefixResolved_iff.mpr ⟨h₁, h₂, fun l₁ a l₂ hl kv hkv => ?_⟩
  obtain ⟨b, hb, hbv⟩ := h₃ l₁ a l₂ hl kv hkv
  exact ⟨b, List.mem_append_left _ hb, hbv⟩

/--
**The difference between the two assumptions.** An input is writer-first if and only if it
satisfies `prefixResolved` and no arrival has an external read of its own last write.
-/
theorem writerFirst_iff_prefixResolved_and :
    writerFirst l ↔ prefixResolved l ∧
      ∀ a ∈ l, ∀ kv ∈ a.txn.extReads, a.txn.lastWrite kv.1 ≠ some kv.2 := by
  constructor
  · intro h
    refine ⟨h.prefixResolved, fun a ha kv hkv hown => ?_⟩
    obtain ⟨h₁, -, h₃⟩ := writerFirst_iff.mp h
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    obtain ⟨b, hb, hbv⟩ := h₃ l₁ a l₂ rfl kv hkv
    exact (List.pairwise_append.mp h₁).2.2 b hb a List.mem_cons_self kv.1 kv.2 hbv hown
  · rintro ⟨h, hown⟩
    obtain ⟨h₁, h₂, h₃⟩ := prefixResolved_iff.mp h
    refine writerFirst_iff.mpr ⟨h₁, h₂, fun l₁ a l₂ hl kv hkv => ?_⟩
    obtain ⟨b, hb, hbv⟩ := h₃ l₁ a l₂ hl kv hkv
    rcases List.mem_append.mp hb with hb | hb
    · exact ⟨b, hb, hbv⟩
    · rw [List.mem_singleton.mp hb] at hbv
      exact absurd hbv (hown a (by simp [hl]) kv hkv)

/--
If an input satisfies `prefixResolved` and its history satisfies a level, then the input is
writer-first. The reason is that the history is differentiated. If a transaction has an external
read of its own last write, such a history violates each level.
-/
theorem prefixResolved.writerFirst_of_sat (h : prefixResolved l) {I : Level}
    (hs : ofTrace l ⊨ I) : writerFirst l := by
  refine writerFirst_iff_prefixResolved_and.mpr ⟨h, fun a ha kv hkv => ?_⟩
  obtain ⟨t, ht, -, htx⟩ := exists_mem_ofTrace_of_mem ha
  rw [← htx] at hkv ⊢
  exact hs.lastWrite_ne_of_mem_extReads h.differentiated ht hkv

/-- The history of a writer-first input is differentiated. -/
theorem writerFirst.differentiated (h : writerFirst l) : (ofTrace l).Differentiated := h.1

/-- The history of a writer-first input is internally consistent. -/
theorem writerFirst.intConsistent (h : writerFirst l) : (ofTrace l).IntConsistent := h.2.1

/-- Each external read of the history of a writer-first input has a writer. -/
theorem writerFirst.readsResolved (h : writerFirst l) : (ofTrace l).ReadsResolved :=
  h.prefixResolved.readsResolved

/-- The history of a writer-first input is well-formed. -/
theorem writerFirst.wellFormed (h : writerFirst l) : (ofTrace l).WellFormed :=
  h.prefixResolved.wellFormed

/-- A prefix of a writer-first input is writer-first. -/
theorem writerFirst.of_prefix (h : writerFirst l₂) (hp : l₁ <+: l₂) : writerFirst l₁ :=
  ⟨h.1.of_le (ofTrace_le_of_prefix hp), h.2.1.of_le (ofTrace_le_of_prefix hp),
    fun p a hp' => h.2.2 p a (hp'.trans hp)⟩

/-- A writer-first input of natural numbers is clean. -/
theorem writerFirst.clean {l : List (Arrival ℕ ℕ)} (h : writerFirst l) : Targets.Clean l :=
  h.prefixResolved.clean

/-- The empty input is writer-first. -/
theorem writerFirst_nil : writerFirst ([] : List (Arrival κ ν)) :=
  writerFirst_iff.mpr ⟨List.Pairwise.nil, by simp, by simp⟩

/--
One more arrival `a` keeps an input writer-first if and only if three conditions hold. The new
history is differentiated, and `a` is internally consistent. Each external read of `a` has a
writer in the old history.
-/
theorem writerFirst_concat_iff :
    writerFirst (l ++ [a]) ↔ writerFirst l ∧ (ofTrace (l ++ [a])).Differentiated ∧
      a.txn.IntConsistent ∧
        ∀ kv ∈ a.txn.extReads, ((ofTrace l).writer? kv.1 kv.2).isSome := by
  constructor
  · intro h
    exact ⟨h.of_prefix (List.prefix_append _ _), h.1, (intConsistent_ofTrace_concat_iff.mp h.2.1).2,
      h.2.2 l a (List.prefix_refl _)⟩
  · rintro ⟨h, hd, hc, hr⟩
    refine ⟨hd, intConsistent_ofTrace_concat_iff.mpr ⟨h.2.1, hc⟩, fun p b hp => ?_⟩
    rcases List.prefix_concat_iff.mp hp with e | hp
    · obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
      rw [List.singleton_inj.mp e']
      exact hr
    · exact h.2.2 p b hp

/--
A differentiated input is writer-first if each transaction is internally consistent and has no
external read.
-/
theorem writerFirst_of_extReads_eq_nil (hd : (ofTrace l).Differentiated)
    (h : ∀ a ∈ l, a.txn.IntConsistent ∧ a.txn.extReads = []) : writerFirst l :=
  writerFirst_iff.mpr ⟨differentiated_ofTrace_iff.mp hd, fun a ha => (h a ha).1,
    fun l₁ a l₂ hl kv hkv => by simp [(h a (by simp [hl])).2] at hkv⟩

/-! ### Decision procedures and an example -/

/-- `prefixResolved l` is decidable. The test modules use this instance in `#guard`. -/
instance (l : List (Arrival κ ν)) : Decidable (prefixResolved l) :=
  decidable_of_iff ((ofTrace l).Differentiated ∧ (ofTrace l).IntConsistent ∧
    ∀ p ∈ l.inits, (ofTrace p).ReadsResolved) (by simp only [prefixResolved, List.mem_inits])

/-- `writerFirst l` is decidable. The test modules use this instance in `#guard`. -/
instance (l : List (Arrival κ ν)) : Decidable (writerFirst l) :=
  decidable_of_iff _ writerFirst_iff_prefixResolved_and.symm

/-- The input has one transaction. It reads the value 7 of key 0 and then writes 7 to key 0. The
input satisfies `prefixResolved`, because the transaction is the writer of its external read. -/
theorem prefixResolved_selfRead :
    prefixResolved [(⟨0, ⟨[.read 0 7, .write 0 7]⟩⟩ : Arrival ℕ ℕ)] := by decide

/-- The input of `prefixResolved_selfRead` is not writer-first, because no earlier arrival writes
the value. -/
theorem not_writerFirst_selfRead :
    ¬ writerFirst [(⟨0, ⟨[.read 0 7, .write 0 7]⟩⟩ : Arrival ℕ ℕ)] := by decide

end Admissible

end IsolationMonitoring
