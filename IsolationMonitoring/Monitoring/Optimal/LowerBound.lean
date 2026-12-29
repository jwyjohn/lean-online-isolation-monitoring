module

public import IsolationMonitoring.Monitoring.Optimal.Basic
public import IsolationMonitoring.Monitoring.Optimal.EmptyInput
public import IsolationMonitoring.Monitoring.Optimal.NoBlindOverwrite
public import IsolationMonitoring.Monitoring.Optimal.Size
public import IsolationMonitoring.Monitoring.Staleness.Basic
public import IsolationMonitoring.Monitoring.Staleness.Serial
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log

/-!
# Lower bounds in bits for CC through SER

The lower bounds hold even when each overwrite requires an external read of the same key.
The family `input R` has no blind overwrite. Each of the first `m` sessions writes two versions
of one key. Each of the next `m` sessions reads the new version of a set of keys.
The relation `R` gives these sets. By `sat_input`, each input satisfies all six levels.

The continuation `probe i j` tests one entry of `R`. The theorem `sat_probe_iff` gives its verdict.
Thus `distinguishable` separates the inputs in pairs. For `m = n / 2`, each input is in `Bounded n`.
Let `A` be `noBlindOverwrite`, `resolvedUpdate`, `noLateWriter` or `writerFirst`.
For CC through SER, let the checker be correct on all of `A`. A code for its states on inputs
in `A` that satisfy `Bounded n` requires at least `(n / 2) ^ 2` bits.

The set `Admissible.updateStale d` limits the age of each version that an external read returns.
In `Sessions.input`, session 0 writes a chain of `d` versions. Each other session reads one of
these versions. For CC through SER, let the checker be correct on `updateStale d`.
Assume `1 ≤ K` and `d ≤ V`. On `SI.Within d K V S`, `pow_le_two_pow_updateStale` requires
at least `d ^ (S - 1)` codes. The theorem `needsBits_updateStale` gives a lower bound of
`(S - 1) * Nat.log 2 d` bits on this class.

In `Subsets.input` each key has a writer session. Each other session can read its new version
or skip that key. With `K ≤ S`, `2 ≤ d` and `2 ≤ V`, the same correctness condition requires
at least `K * (S - 1)` bits on `SI.Within d K V S`. Each probe stays in that class.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.LowerBound

open History OnlineChecker Staleness

variable {m n : ℕ} {I : Level}

/-- Session `k` writes 0 to key `k`. Its next transaction reads 0 and writes 1 to that key. -/
def pair (k : ℕ) : List (Arrival ℕ ℕ) :=
  [⟨k, ⟨[.write k 0]⟩⟩, ⟨k, ⟨[.read k 0, .write k 1]⟩⟩]

/-- The two writers of each key below `m`. -/
def writers (m : ℕ) : List (Arrival ℕ ℕ) := (List.range m).flatMap pair

/-- A transaction that reads value 1 from each key in `ks`. -/
def readOnes (ks : List ℕ) : Txn ℕ ℕ := ⟨ks.map fun k => .read k 1⟩

/-- The keys that session `m + j` reads. -/
def keys (R : Fin m → Fin m → Bool) (j : Fin m) : List ℕ :=
  ((List.finRange m).filter fun i => R i j).map Fin.val

/-- One transaction per session, with session indices from `s` through `s + m - 1`. -/
def readers (s : ℕ) (f : Fin m → Txn ℕ ℕ) : List (Arrival ℕ ℕ) :=
  (List.finRange m).map fun j => ⟨s + j.val, f j⟩

/-- Each session `m + j` reads value 1 of key `i` exactly when `R i j` is true. -/
def input (R : Fin m → Fin m → Bool) : List (Arrival ℕ ℕ) :=
  writers m ++ readers m (fun j => readOnes (keys R j))

/-- Session `m + j` reads value 0 of key `i`. -/
def probe (i j : Fin m) : List (Arrival ℕ ℕ) := [⟨m + j.val, ⟨[.read i.val 0]⟩⟩]

variable {R R' : Fin m → Fin m → Bool} {i j : Fin m} {k v : ℕ}
  {l w : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ}

/-! ### The writers -/

private theorem writers_succ (m : ℕ) : writers (m + 1) = writers m ++ pair m := by
  simp [writers, List.range_succ]

private theorem mem_writers :
    a ∈ writers m ↔ ∃ k < m, a = ⟨k, ⟨[.write k 0]⟩⟩ ∨ a = ⟨k, ⟨[.read k 0, .write k 1]⟩⟩ := by
  simp [writers, pair]

private theorem writer_writers :
    ((ofTrace (writers m)).writer? k v).isSome ↔ k < m ∧ v ≤ 1 := by
  rw [writer?_ofTrace_isSome_iff]
  constructor
  · rintro ⟨a, ha, hw⟩
    obtain ⟨x, hx, rfl | rfl⟩ := mem_writers.mp ha <;>
      simp only [Txn.lastWrite, Txn.bufAux, Function.update_apply] at hw <;>
      split at hw <;> simp_all
    omega
  · rintro ⟨hk, hv⟩
    rcases show v = 0 ∨ v = 1 by omega with rfl | rfl
    · exact ⟨_, mem_writers.mpr ⟨k, hk, Or.inl rfl⟩, by simp [Txn.lastWrite, Txn.bufAux]⟩
    · exact ⟨_, mem_writers.mpr ⟨k, hk, Or.inr rfl⟩, by simp [Txn.lastWrite, Txn.bufAux]⟩

/-- A new key permits its first write in any session. -/
theorem append_first {sid : ℕ} (h : Admissible.noBlindOverwrite l)
    (hn : ∀ b ∈ l, ¬ b.txn.Writes k) :
    Admissible.noBlindOverwrite (l ++ [⟨sid, ⟨[.write k v]⟩⟩]) := by
  rw [Admissible.noBlindOverwrite_concat_iff, Admissible.writerFirst_concat_iff,
    differentiated_ofTrace_concat_iff]
  refine ⟨h, ⟨h.1, ⟨h.1.1, ?_⟩, rfl, fun _ hv => absurd hv List.not_mem_nil⟩, ?_⟩
  · intro b hb x y hw hw'
    have he : x ∈ [k] := Txn.writes_of_lastWrite hw'
    exact hn b hb (List.mem_singleton.mp he ▸ Txn.writes_of_lastWrite hw)
  · intro x hx
    obtain rfl : x = k := List.mem_singleton.mp hx
    exact Or.inr hn

/-- An update can read a known value and write a new value in any session. -/
theorem append_update {sid u : ℕ} (h : Admissible.noBlindOverwrite l)
    (hr : ((ofTrace l).writer? k u).isSome) (hn : ¬ ((ofTrace l).writer? k v).isSome) :
    Admissible.noBlindOverwrite (l ++ [⟨sid, ⟨[.read k u, .write k v]⟩⟩]) := by
  rw [Admissible.noBlindOverwrite_concat_iff, Admissible.writerFirst_concat_iff,
    differentiated_ofTrace_concat_iff]
  refine ⟨h, ⟨h.1, ⟨h.1.1, ?_⟩, rfl, ?_⟩, fun _ hx => Or.inl hx⟩
  · intro b hb x y hw hw'
    simp only [Txn.lastWrite, Txn.bufAux, Function.update_apply] at hw'
    split at hw'
    · subst x
      cases hw'
      exact hn (writer?_ofTrace_isSome_iff.mpr ⟨b, hb, hw⟩)
    · contradiction
  · intro kv hkv
    obtain rfl : kv = (k, u) := List.mem_singleton.mp hkv
    exact hr

private theorem noBlindOverwrite_writers (m : ℕ) : Admissible.noBlindOverwrite (writers m) := by
  induction m with
  | zero => exact Admissible.noBlindOverwrite_nil
  | succ m ih =>
    have hn : ∀ b ∈ writers m, ¬ b.txn.Writes m := by
      intro b hb hw
      obtain ⟨k, hk, rfl | rfl⟩ := mem_writers.mp hb <;>
        exact (Nat.ne_of_lt hk) (List.mem_singleton.mp hw).symm
    rw [writers_succ, pair, List.append_cons]
    refine append_update (append_first ih hn) ?_ ?_ <;>
      rw [writer?_ofTrace_concat_isSome_iff, writer_writers] <;> simp [Txn.lastWrite, Txn.bufAux]

/-! ### The readers -/

private theorem readOnes_spec (ks : List ℕ) :
    (readOnes ks).writeKeys = [] ∧ (readOnes ks).IntConsistent ∧
      (readOnes ks).extReads = ks.map (fun k => (k, 1)) := by
  simp only [readOnes, Txn.writeKeys, Txn.IntConsistent, Txn.extReads]
  induction ks with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons k ks ih =>
    simp [Txn.intConsAux, Txn.extReadsAux, Op.writeKey?, ih.2.1, ih.2.2]

private theorem mem_keys : k ∈ keys R j ↔ ∃ i : Fin m, R i j = true ∧ i.val = k := by
  simp [keys]

/-- Each arrival in `readers` has the specified session and transaction. -/
theorem mem_readers {s : ℕ} {f : Fin m → Txn ℕ ℕ} :
    a ∈ readers s f ↔ ∃ j : Fin m, a = ⟨s + j.val, f j⟩ := by
  simp [readers, eq_comm]

/-- Read-only transactions preserve the promise when each external read has an earlier writer. -/
theorem append_readers (h : Admissible.noBlindOverwrite l)
    (hr : ∀ a ∈ w, a.txn.writeKeys = [] ∧ a.txn.IntConsistent ∧
      ∀ kv ∈ a.txn.extReads, ((ofTrace l).writer? kv.1 kv.2).isSome) :
    Admissible.noBlindOverwrite (l ++ w) := by
  induction w using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton w a ih =>
    obtain ⟨hw, hc, ha⟩ := hr a (by simp)
    have hp := ih fun b hb => hr b (List.mem_append_left _ hb)
    have hn : ∀ k, ¬ a.txn.Writes k := by simp [Txn.Writes, hw]
    rw [← List.append_assoc, Admissible.noBlindOverwrite_concat_iff,
      Admissible.writerFirst_concat_iff]
    refine ⟨hp, ⟨hp.1, differentiated_concat_of_not_writes hp.1.1 hn, hc, ?_⟩,
      fun k hk => absurd hk (hn k)⟩
    intro kv hkv
    obtain ⟨b, hb, hv⟩ := writer?_ofTrace_isSome_iff.mp (ha kv hkv)
    exact writer?_ofTrace_isSome_iff.mpr ⟨b, List.mem_append_left _ hb, hv⟩

/-- Each input is writer-first and has no blind overwrite. -/
theorem noBlindOverwrite_input (R : Fin m → Fin m → Bool) :
    Admissible.noBlindOverwrite (input R) := by
  refine append_readers (noBlindOverwrite_writers m) ?_
  intro a ha
  obtain ⟨j, rfl⟩ := mem_readers.mp ha
  obtain ⟨hw, hc, hr⟩ := readOnes_spec (keys R j)
  refine ⟨hw, hc, ?_⟩
  simp only [hr, List.forall_mem_map, writer_writers]
  intro k hk
  obtain ⟨i, -, rfl⟩ := mem_keys.mp hk
  exact ⟨i.isLt, le_rfl⟩

/-- Each probe preserves the promise, including a probe that gives a violation. -/
theorem noBlindOverwrite_probe (R : Fin m → Fin m → Bool) (i j : Fin m) :
    Admissible.noBlindOverwrite (input R ++ probe i j) := by
  refine append_readers (noBlindOverwrite_input R) ?_
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  refine ⟨rfl, rfl, ?_⟩
  intro kv hkv
  obtain rfl : kv = (i.val, 0) := List.mem_singleton.mp hkv
  obtain ⟨b, hb, hw⟩ := writer?_ofTrace_isSome_iff.mp (writer_writers.mpr
    ⟨i.isLt, Nat.zero_le 1⟩)
  exact writer?_ofTrace_isSome_iff.mpr ⟨b, List.mem_append_left _ hb, hw⟩

/-! ### The size limits -/

/-- The input has exactly two versions per key. -/
theorem numVersions_input (R : Fin m → Fin m → Bool) : numVersions (input R) = 2 * m := by
  have hw : numVersions (writers m) = 2 * m := by
    clear R
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [writers_succ, numVersions_append, ih, Nat.mul_succ]
      rfl
  have hr (ks : List ℕ) := (readOnes_spec ks).1
  rw [input, numVersions_append, hw]
  simp [numVersions, readers, Function.comp_def, hr]

/-- All names are below `n` and there are at most `n` versions when `2 * m ≤ n`. -/
theorem bounded_input (R : Fin m → Fin m → Bool) (hn : 2 * m ≤ n) : Bounded n (input R) := by
  refine ⟨fun a ha => ?_, (numVersions_input R).trans_le hn⟩
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨k, hk, rfl | rfl⟩ := mem_writers.mp ha <;> simp <;> omega
  · obtain ⟨j, rfl⟩ := mem_readers.mp ha
    refine ⟨by dsimp; omega, ?_⟩
    intro o ho
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ho
    obtain ⟨i, -, rfl⟩ := mem_keys.mp hk
    have hi := i.isLt
    simp
    omega

/-- A probe uses names from the input and adds no version. -/
theorem bounded_probe (R : Fin m → Fin m → Bool) (i j : Fin m) (hn : 2 * m ≤ n) :
    Bounded n (input R ++ probe i j) := by
  obtain ⟨hs, hv⟩ := bounded_input R hn
  rw [probe, Bounded, namesBelow_concat, numVersions_concat_of_not_writes _ rfl]
  refine ⟨⟨hs, by dsimp; omega, ?_⟩, hv⟩
  intro o ho
  obtain rfl : o = Op.read i.val 0 := List.mem_singleton.mp ho
  have hi := i.isLt
  simp
  omega

/-! ### Before the probe -/

private theorem fresh_writers (m : ℕ) : Fresh 1 (writers m) ∧
    ∀ k < m, (versions (writers m) k).take 1 = [1] := by
  induction m with
  | zero => exact ⟨fresh_nil _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    rw [writers_succ, pair, List.append_cons]
    refine ⟨fresh_concat.mpr ⟨fresh_concat.mpr ⟨ih.1, fun _ h => absurd h List.not_mem_nil⟩,
      ?_⟩, ?_⟩
    · intro kv hkv
      obtain rfl : kv = (m, 0) := List.mem_singleton.mp hkv
      rw [versions_concat]
      simp [Txn.lastWrite, Txn.bufAux]
    · intro k hk
      rw [versions_concat, versions_concat]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | h
      · simp [Txn.lastWrite, Txn.bufAux]
      · simp [Txn.lastWrite, Txn.bufAux, Function.update_of_ne h.ne, ih.2 k h]

private theorem fresh_readers (h : ∀ a ∈ w, ∃ ks, a.txn = readOnes ks ∧ ∀ k ∈ ks, k < m) :
    Fresh 1 (writers m ++ w) ∧ ∀ k < m, (versions (writers m ++ w) k).take 1 = [1] := by
  induction w using List.reverseRecOn with
  | nil => simpa using fresh_writers m
  | append_singleton w a ih =>
    obtain ⟨ks, he, hk⟩ := h a (by simp)
    obtain ⟨hf, hv⟩ := ih fun b hb => h b (List.mem_append_left _ hb)
    rw [← List.append_assoc, fresh_concat]
    refine ⟨⟨hf, ?_⟩, ?_⟩
    · intro kv hkv
      rw [he, (readOnes_spec _).2.2] at hkv
      obtain ⟨k, hmem, rfl⟩ := List.mem_map.mp hkv
      rw [hv k (hk k hmem)]
      exact List.mem_cons_self
    · intro k hkm
      have hw : ¬ a.txn.Writes k := by simp [Txn.Writes, he, (readOnes_spec _).1]
      rw [versions_concat, Txn.lastWrite_eq_none.mpr hw]
      exact hv k hkm

/-- Before the probe, all reads see the latest version in arrival order. Each level holds. -/
theorem sat_input (I : Level) (R : Fin m → Fin m → Bool) : ofTrace (input R) ⊨ I := by
  refine sat_of_fresh_one I (noBlindOverwrite_input R).1.1 (fresh_readers ?_).1
  intro a ha
  obtain ⟨j, rfl⟩ := mem_readers.mp ha
  refine ⟨keys R j, rfl, ?_⟩
  intro k hk
  obtain ⟨i, -, rfl⟩ := mem_keys.mp hk
  exact i.isLt

/-! ### Session order and the two verdicts -/

variable {s : ℕ} {f : Fin m → Txn ℕ ℕ} {x : Txn ℕ ℕ} {t : TxnId}

private theorem session_readers (s : ℕ) (f : Fin m → Txn ℕ ℕ) (j : Fin m) :
    (ofTrace (readers s f)).session (s + j.val) = [f j] := by
  have hf : ((List.finRange m).filter fun i => s + i.val = s + j.val) = [j] := by
    by_contra hn
    rcases ((List.Nodup.filter _ (List.nodup_finRange m)).ne_singleton_iff j).mp hn with
      he | ⟨i, hi, hne⟩
    · have hm : j ∈ ((List.finRange m).filter fun i => s + i.val = s + j.val) := by simp
      rw [he] at hm
      contradiction
    · exact hne (Fin.ext (Nat.add_left_cancel (of_decide_eq_true (List.mem_filter.mp hi).2)))
  simp only [session_ofTrace, readers, List.filter_map, Function.comp_def, hf, List.map_cons,
    List.map_nil]

private theorem session_empty (hl : ∀ a ∈ l, a.sid < s) (j : Fin m) :
    (ofTrace l).session (s + j.val) = [] := by
  by_contra hn
  obtain ⟨a, ha, he⟩ := session_ofTrace_ne_nil_iff.mp hn
  have := hl a ha
  omega

/-- Each new reader session contains its specified transaction. -/
theorem session_append_readers (hl : ∀ a ∈ l, a.sid < s) (f : Fin m → Txn ℕ ℕ)
    (j : Fin m) : (ofTrace (l ++ readers s f)).session (s + j.val) = [f j] := by
  rw [session_ofTrace_append, session_readers, session_empty hl j, List.nil_append]

/-- A new session with one reader and its probe contains these two transactions in order. -/
theorem session_probe (hl : ∀ a ∈ l, a.sid < s) (f : Fin m → Txn ℕ ℕ) (j : Fin m)
    (x : Txn ℕ ℕ) :
    (ofTrace (l ++ readers s f ++ [⟨s + j.val, x⟩])).session (s + j.val) = [f j, x] := by
  rw [session_ofTrace_append, session_append_readers hl]
  simp [session_ofTrace]

private theorem cases_append_readers
    (ht : t ∈ ofTrace (l ++ readers s f ++ [⟨s + j.val, x⟩])) :
    let T := (ofTrace (l ++ readers s f ++ [⟨s + j.val, x⟩])).txn t
    (t ∈ ofTrace l ∧ T = (ofTrace l).txn t) ∨
      (∃ z : Fin m, t = ⟨s + z.val, ((ofTrace l).session (s + z.val)).length⟩ ∧ T = f z) ∨
      (t = ⟨s + j.val, ((ofTrace l).session (s + j.val)).length + 1⟩ ∧ T = x) := by
  dsimp only
  rw [ofTrace_concat, add] at ht ⊢
  rcases mem_push.mp ht with ht | rfl
  · rw [txn_push_of_mem _ _ ht]
    by_cases h : t ∈ ofTrace l
    · exact Or.inl ⟨h, txn_of_le (ofTrace_le_of_prefix (List.prefix_append _ _)) h⟩
    have hs : (ofTrace (readers s f)).session t.sid ≠ [] := by
      intro he
      rw [mem_def, session_ofTrace_append, he, List.append_nil] at ht
      exact h ht
    obtain ⟨a, ha, he⟩ := session_ofTrace_ne_nil_iff.mp hs
    obtain ⟨z, rfl⟩ := mem_readers.mp ha
    change s + z.val = t.sid at he
    rw [mem_def, ← he, session_ofTrace_append, session_readers, List.length_append] at ht
    rw [mem_def, ← he] at h
    have heq : t.idx = ((ofTrace l).session (s + z.val)).length :=
      Nat.le_antisymm (Nat.le_of_lt_succ ht) (Nat.le_of_not_gt h)
    refine Or.inr (Or.inl ⟨z, by rw [← heq, he], ?_⟩)
    rw [txn, ← he, heq, session_ofTrace_append, session_readers,
      List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    rfl
  · refine Or.inr (Or.inr ⟨?_, txn_push_nextId _ _ _⟩)
    simp only [nextId, session_ofTrace_append, session_readers, List.length_append]
    rfl

/-- The transactions are those of the prefix, one reader per new session and one probe. -/
theorem cases_readers (hl : ∀ a ∈ l, a.sid < s)
    (ht : t ∈ ofTrace (l ++ readers s f ++ [⟨s + j.val, x⟩])) :
    let T := (ofTrace (l ++ readers s f ++ [⟨s + j.val, x⟩])).txn t
    (t ∈ ofTrace l ∧ T = (ofTrace l).txn t) ∨
      (∃ z : Fin m, t = ⟨s + z.val, 0⟩ ∧ T = f z) ∨ (t = ⟨s + j.val, 1⟩ ∧ T = x) := by
  simpa only [session_empty hl, List.length_nil, Nat.zero_add] using cases_append_readers ht

variable {H : History ℕ ℕ}

/-- The writer of version `v` of key `k` has identifier `⟨k, v⟩`. -/
private def IndexedWrites (H : History ℕ ℕ) : Prop :=
  ∀ t k, H.toAbs.Writes t k → t.sid = k ∧ (H.txn t).lastWrite k = some t.idx

private theorem IndexedWrites.writer (hw : IndexedWrites H) (h : H.writer? k v = some t) :
    t = ⟨k, v⟩ := by
  have hv := lastWrite_of_writer? h
  obtain ⟨hs, hi⟩ := hw t k (Txn.writes_of_lastWrite hv)
  rw [← hs, ← Option.some.inj (hi.symm.trans hv)]

private theorem IndexedWrites.read (hw : IndexedWrites H) (hr : H.ReadsResolved)
    (ht : t ∈ H) (he : (k, v) ∈ (H.txn t).extReads) : H.toAbs.wrK k ⟨k, v⟩ t := by
  obtain ⟨w, h⟩ := Option.isSome_iff_exists.mp (hr t (mem_ids.mpr ht) (k, v) he)
  exact mem_toAbs_reads.mpr ⟨v, he, (hw.writer h) ▸ h⟩

/-- A session that reads two versions in reverse order violates CC. -/
private theorem not_cc_of_decrease {u : ℕ} {b : Txn ℕ ℕ} (pre : List (Txn ℕ ℕ))
    (hw : IndexedWrites H) (hr : H.ReadsResolved) (hs : H.session s = pre ++ [x, b])
    (hx : (k, v) ∈ x.extReads) (hb : (k, u) ∈ b.extReads) (hlt : u < v) : ¬ H ⊨ .cc := by
  have hm : (⟨s, pre.length + 1⟩ : TxnId) ∈ H := by simp [mem_def, hs]
  have h₀ : H.toAbs.wrK k ⟨k, v⟩ ⟨s, pre.length⟩ := by
    apply hw.read hr (by simp [mem_def, hs])
    rw [txn, hs, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    exact hx
  have h₁ : H.toAbs.wrK k ⟨k, u⟩ ⟨s, pre.length + 1⟩ := by
    apply hw.read hr hm
    rw [txn, hs, List.getD_append_right _ _ _ _ (Nat.le_succ _),
      show pre.length.succ - pre.length = 1 by omega]
    exact hb
  have hp : Relation.TransGen H.toAbs.rel ⟨k, v⟩ ⟨s, pre.length + 1⟩ :=
    .tail (.single (Or.inr h₀.wr)) (Or.inl ⟨rfl, Nat.lt_succ_self _, hm⟩)
  obtain ⟨p, he⟩ := List.getElem?_of_mem h₁
  rintro ⟨co, hc⟩
  have := hc.strictTotal
  have hne : (⟨k, v⟩ : TxnId) ≠ ⟨k, u⟩ := fun e => hlt.ne' (congrArg TxnId.idx e)
  have hback := hc.ax _ p k _ _ he hne (toAbs_writes_of_wrK h₀) hp
  have hf : co ⟨k, u⟩ ⟨k, v⟩ :=
    hc.rel_le _ _ (Or.inl ⟨rfl, hlt, writer_mem_of_mem_reads h₀⟩)
  exact Std.Irrefl.irrefl (r := co) _ (IsTrans.trans _ _ _ hf hback)

/--
Ranks increase in each session. Each read comes after its writer and before each later writer
of the key, except when the reader is that writer. Each total extension then gives SER.
-/
private theorem ser_of_rank (hw : IndexedWrites H) (rank : ℕ → ℕ → ℕ)
    (hs : ∀ s, StrictMono (rank s))
    (hr : ∀ t ∈ H, ∀ k v, (k, v) ∈ (H.txn t).extReads →
      rank k v < rank t.sid t.idx ∧
        ∀ u, v < u → (⟨k, u⟩ : TxnId) ≠ t → H.toAbs.Writes ⟨k, u⟩ k →
          rank t.sid t.idx < rank k u) : H ⊨ .ser := by
  let r (a b : TxnId) := rank a.sid a.idx < rank b.sid b.idx
  have : IsStrictOrder TxnId r :=
    { irrefl := fun _ => Nat.lt_irrefl _
      trans := fun _ _ _ => Nat.lt_trans }
  obtain ⟨co, hco, hle⟩ := Acyclic.exists_strictTotalOrder
    (acyclic_of_le_strictOrder (r := r) le_rfl)
  have hread : ∀ k w t, H.toAbs.wrK k w t →
      r w t ∧ ∀ a, H.toAbs.Writes a k → a ≠ w → a ≠ t → r a w ∨ r t a := by
    intro k w t h
    obtain ⟨v, hv, he⟩ := mem_toAbs_reads.mp h
    obtain ⟨hlt, hu⟩ := hr t (mem_of_mem_reads h) k v hv
    obtain rfl := hw.writer he
    refine ⟨hlt, ?_⟩
    rintro ⟨s, u⟩ ha hne hat
    have heq : s = k := (hw _ _ ha).1
    subst s
    rcases Nat.lt_trichotomy u v with h | rfl | h
    · exact Or.inl (hs _ h)
    · exact absurd rfl hne
    · exact Or.inr (hu u h hat ha)
  refine ⟨co, hco, ?_, ?_⟩
  · rintro a b (h | h)
    · apply hle
      change rank a.sid a.idx < rank b.sid b.idx
      rw [h.1]
      exact hs _ h.2.1
    · obtain ⟨k, hk⟩ := AbsHistory.wr_iff.mp h
      exact hle _ _ (hread k a b hk).1
  · intro t p k w a he hne ha hp
    have ht : a ≠ t := by
      rintro rfl
      exact Std.Irrefl.irrefl (r := co) _ hp
    rcases (hread k w t (List.mem_of_getElem? he)).2 a ha hne ht with h | h
    · exact hle _ _ h
    · exact absurd (IsTrans.trans _ _ _ (hle _ _ h) hp) (Std.Irrefl.irrefl (r := co) t)

/-! ### The probe of a relation -/

private theorem sid_writers (a : Arrival ℕ ℕ) (ha : a ∈ writers m) : a.sid < m := by
  obtain ⟨k, hk, rfl | rfl⟩ := mem_writers.mp ha <;> exact hk

private theorem session_writers (hk : k < m) :
    (ofTrace (writers m)).session k = [⟨[.write k 0]⟩, ⟨[.read k 0, .write k 1]⟩] := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [writers_succ, session_ofTrace_append]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | h
    · have hn : (ofTrace (writers k)).session k = [] := by
        by_contra he
        obtain ⟨a, ha, hs⟩ := session_ofTrace_ne_nil_iff.mp he
        exact (sid_writers a ha).ne hs
      rw [hn]
      simp [session_ofTrace, pair]
    · rw [ih h]
      simp [session_ofTrace, pair, h.ne']

private theorem cases_writers (ht : t ∈ ofTrace (writers m)) :
    t.sid < m ∧
    ((t.idx = 0 ∧ (ofTrace (writers m)).txn t = ⟨[.write t.sid 0]⟩) ∨
      (t.idx = 1 ∧ (ofTrace (writers m)).txn t = ⟨[.read t.sid 0, .write t.sid 1]⟩)) := by
  obtain ⟨a, ha, he, -⟩ := exists_arrival_of_mem_ofTrace ht
  have hs : t.sid < m := he ▸ sid_writers a ha
  rw [mem_def, session_writers hs] at ht
  change t.idx < 2 at ht
  refine ⟨hs, ?_⟩
  rw [txn, session_writers hs]
  rcases show t.idx = 0 ∨ t.idx = 1 by omega with h | h
  · exact Or.inl ⟨h, by rw [h]; rfl⟩
  · exact Or.inr ⟨h, by rw [h]; rfl⟩

private theorem IndexedWrites.probe (hw : IndexedWrites (ofTrace l)) (hl : ∀ a ∈ l, a.sid < s)
    (hf : ∀ z, (f z).writeKeys = []) (hx : x.writeKeys = []) (j : Fin m) :
    IndexedWrites (ofTrace (l ++ readers s f ++ [⟨s + j.val, x⟩])) := by
  intro t k h
  have ht := mem_of_toAbs_writes h
  rw [toAbs_writes_iff, Txn.Writes] at h
  rcases cases_readers hl ht with ⟨_, he⟩ | ⟨z, _, he⟩ | ⟨_, he⟩
  · rw [he] at h ⊢
    exact hw t k h
  · rw [he, hf] at h
    contradiction
  · rw [he, hx] at h
    contradiction

private theorem indexed_probe (R : Fin m → Fin m → Bool) (i j : Fin m) :
    IndexedWrites (ofTrace (input R ++ probe i j)) := by
  refine IndexedWrites.probe ?_ sid_writers (fun z => (readOnes_spec _).1) rfl j
  intro t k h
  obtain ⟨-, ht⟩ := cases_writers (mem_of_toAbs_writes h)
  rw [toAbs_writes_iff] at h
  rcases ht with ⟨hi, he⟩ | ⟨hi, he⟩ <;> rw [he] at h <;>
    obtain rfl : k = t.sid := List.mem_singleton.mp h <;>
    simp [he, hi, Txn.lastWrite, Txn.bufAux]

private theorem not_cc_probe (h : R i j = true) : ¬ ofTrace (input R ++ probe i j) ⊨ .cc := by
  refine not_cc_of_decrease (k := i.val) [] (indexed_probe R i j)
    (noBlindOverwrite_probe R i j).writerFirst.readsResolved
    (session_probe sid_writers _ j _) ?_ List.mem_cons_self Nat.zero_lt_one
  rw [(readOnes_spec _).2.2]
  exact List.mem_map.mpr ⟨i.val, mem_keys.mpr ⟨i, h, rfl⟩, rfl⟩

/--
The two transactions of the probe session have ranks 6 and 7.
The second writer of the probe key has rank 8. The other second writers have rank 5.
The other readers have rank 9.
-/
private def probeRank (i j : Fin m) (s p : ℕ) : ℕ :=
  if s < m then 5 * p + (if s = i.val then 3 else 0)
  else if s = m + j.val then 6 + p else 9 + p

private theorem ser_probe (h : R i j = false) : ofTrace (input R ++ probe i j) ⊨ .ser := by
  refine ser_of_rank (indexed_probe R i j) (probeRank i j) ?_ ?_
  · intro s x y hxy
    unfold probeRank
    split_ifs <;> omega
  intro t ht k v hr
  unfold input probe at ht hr
  rcases cases_readers sid_writers ht with ⟨ht, he⟩ | ⟨z, rfl, he⟩ | ⟨rfl, he⟩
  · obtain ⟨hs, ⟨_, hw⟩ | ⟨hi, hw⟩⟩ := cases_writers ht
    · rw [he, hw] at hr
      exact absurd hr List.not_mem_nil
    rw [he, hw] at hr
    obtain ⟨rfl, rfl⟩ : k = t.sid ∧ v = 0 := Prod.mk.inj (List.mem_singleton.mp hr)
    simp only [probeRank, ite_eq_left hs, hi]
    refine ⟨by omega, ?_⟩
    intro u hu hne _
    have hne' : u ≠ t.idx := fun e => hne (by rw [e])
    omega
  · rw [he, (readOnes_spec _).2.2] at hr
    obtain ⟨k', hk, he'⟩ := List.mem_map.mp hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
    obtain ⟨p, hp, rfl⟩ := mem_keys.mp hk
    have hne : p.val ≠ i.val ∨ z.val ≠ j.val := by
      by_contra! hh
      rw [Fin.ext hh.1, Fin.ext hh.2, h] at hp
      contradiction
    simp only [probeRank, ite_eq_left p.isLt,
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right m z.val))]
    constructor
    · split_ifs <;> omega
    · intro u hu _ _
      split_ifs <;> omega
  · rw [he] at hr
    obtain ⟨rfl, rfl⟩ : k = i.val ∧ v = 0 := Prod.mk.inj (List.mem_singleton.mp hr)
    simp only [probeRank, ite_eq_left i.isLt,
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right m j.val)), ite_true]
    exact ⟨by omega, fun u hu _ _ => by omega⟩

/-- From CC through SER, the probe succeeds exactly when session `m + j` did not read key `i`. -/
theorem sat_probe_iff (hi : Level.cc ≤ I) (R : Fin m → Fin m → Bool) (i j : Fin m) :
    ofTrace (input R ++ probe i j) ⊨ I ↔ R i j = false := by
  refine ⟨fun hs => ?_, fun h => (ser_probe h).mono (Level.le_ser I)⟩
  cases h : R i j with
  | false => rfl
  | true => exact absurd (hs.mono hi) (not_cc_probe h)

/-- A probe at an entry where two relations differ distinguishes the two inputs. -/
theorem distinguishable (hi : Level.cc ≤ I) (hne : R ≠ R') :
    Distinguishable I Admissible.noBlindOverwrite (input R) (input R') := by
  obtain ⟨i, hi'⟩ := Function.ne_iff.mp hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi'
  refine ⟨probe i j, noBlindOverwrite_probe R i j, noBlindOverwrite_probe R' i j, ?_⟩
  rw [sat_probe_iff hi, sat_probe_iff hi]
  cases h : R i j <;> cases h' : R' i j <;> simp_all

/-! ### The lower bounds -/

private theorem needsBits_of_subset {A : List (Arrival ℕ ℕ) → Prop}
    (hA : ∀ l, Admissible.noBlindOverwrite l → A l) (hi : Level.cc ≤ I) (n : ℕ) :
    NeedsBits I A (fun l => Admissible.noBlindOverwrite l ∧ Bounded n l) ((n / 2) ^ 2) := by
  refine NeedsBits.of_distinguishable_card (input (m := n / 2))
    (fun R => ⟨noBlindOverwrite_input R, bounded_input R (by omega)⟩)
    (fun _ _ h => (distinguishable hi h).mono hA) ?_
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_two, Nat.pow_mul]
  exact le_rfl

/-- For CC through SER, let the checker be correct on `noBlindOverwrite`.
Its states on inputs in this set within `Bounded n` require at least `(n / 2) ^ 2` bits. -/
theorem needsBits_noBlindOverwrite (hi : Level.cc ≤ I) (n : ℕ) :
    NeedsBits I Admissible.noBlindOverwrite
      (fun l => Admissible.noBlindOverwrite l ∧ Bounded n l) ((n / 2) ^ 2) :=
  needsBits_of_subset (fun _ h => h) hi n

/-- For CC through SER, correctness on `resolvedUpdate` requires at least `(n / 2) ^ 2` bits
to encode the states on this set within `Bounded n`. -/
theorem needsBits_resolvedUpdate (hi : Level.cc ≤ I) (n : ℕ) :
    NeedsBits I Admissible.resolvedUpdate
      (fun l => Admissible.resolvedUpdate l ∧ Bounded n l) ((n / 2) ^ 2) :=
  (needsBits_of_subset (fun _ h => h.resolvedUpdate) hi n).mono
    fun _ h => ⟨h.1.resolvedUpdate, h.2⟩

/-- For CC through SER, correctness on `noLateWriter` requires at least `(n / 2) ^ 2` bits
to encode the states on this set within `Bounded n`. -/
theorem needsBits_noLateWriter (hi : Level.cc ≤ I) (n : ℕ) :
    NeedsBits I Admissible.noLateWriter
      (fun l => Admissible.noLateWriter l ∧ Bounded n l) ((n / 2) ^ 2) :=
  (needsBits_of_subset (fun _ h => h.noLateWriter) hi n).mono fun _ h => ⟨h.1.noLateWriter, h.2⟩

/-- For CC through SER, correctness on `writerFirst` requires at least `(n / 2) ^ 2` bits
to encode the states on this set within `Bounded n`. -/
theorem needsBits_writerFirst (hi : Level.cc ≤ I) (n : ℕ) :
    NeedsBits I Admissible.writerFirst
      (fun l => Admissible.writerFirst l ∧ Bounded n l) ((n / 2) ^ 2) :=
  (needsBits_of_subset (fun _ h => h.writerFirst) hi n).mono fun _ h => ⟨h.1.writerFirst, h.2⟩

end IsolationMonitoring.Optimal.LowerBound

/-! ### Inputs with a limit on arrival staleness -/

namespace IsolationMonitoring

namespace Admissible

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]

/-- Inputs without a blind overwrite and with arrival staleness `d`. -/
def updateStale (d : ℕ) (l : List (Arrival κ ν)) : Prop :=
  noBlindOverwrite l ∧ Staleness.Fresh d l

instance (d : ℕ) (l : List (Arrival κ ν)) : Decidable (updateStale d l) :=
  decidable_of_iff (noBlindOverwrite l ∧ ∀ q ∈ l.inits, ∀ a ∈ q.getLast?,
    ∀ kv ∈ a.txn.extReads, kv.2 ∈ (Staleness.versions q.dropLast kv.1).take d)
    (and_congr_right fun _ => (List.forall_prefix_concat_iff
      (P := fun (p : List (Arrival κ ν)) (a : Arrival κ ν) =>
        ∀ kv ∈ a.txn.extReads, kv.2 ∈ (Staleness.versions p kv.1).take d)).symm)

/-- The two conditions hold at each prefix. -/
theorem updateStale.of_prefix {d : ℕ} {l p : List (Arrival κ ν)}
    (h : updateStale d l) (hp : p <+: l) : updateStale d p :=
  ⟨h.1.of_prefix hp, h.2.of_prefix hp⟩

end Admissible

/-- Inputs in `updateStale d` with keys below `K`, values below `V` and sessions below `S`. -/
def SI.Within (d K V S : ℕ) (l : List (Arrival ℕ ℕ)) : Prop :=
  Admissible.updateStale d l ∧ Optimal.NamesBelow S K V l

instance (d K V S : ℕ) (l : List (Arrival ℕ ℕ)) : Decidable (SI.Within d K V S l) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Each prefix satisfies the same limits. -/
theorem SI.Within.of_prefix {d K V S : ℕ} {l p : List (Arrival ℕ ℕ)}
    (h : SI.Within d K V S l) (hp : p <+: l) : SI.Within d K V S p :=
  ⟨h.1.of_prefix hp, h.2.of_prefix hp⟩

namespace Optimal.LowerBound

open History OnlineChecker Staleness

variable {d m K V S : ℕ} {I : Level}

namespace Sessions

/-- Each writer after the first reads the previous version of key 0. -/
def writer : ℕ → Txn ℕ ℕ
  | 0 => ⟨[.write 0 0]⟩
  | v + 1 => ⟨[.read 0 v, .write 0 (v + 1)]⟩

/-- Session 0 writes the versions from 0 through `d - 1` in order. -/
def chain (d : ℕ) : List (Arrival ℕ ℕ) :=
  (List.range d).map fun v => ⟨0, writer v⟩

/-- A transaction that reads version `v` of key 0. -/
def read (v : ℕ) : Txn ℕ ℕ := ⟨[.read 0 v]⟩

/-- After the chain, session `1 + j` reads version `g j`. -/
def input (g : Fin m → Fin d) : List (Arrival ℕ ℕ) :=
  chain d ++ readers 1 (fun j => read (g j).val)

/-- Session `1 + j` reads version `v` after its first read. -/
def probe (j : Fin m) (v : Fin d) : List (Arrival ℕ ℕ) := [⟨1 + j.val, read v.val⟩]

variable {g g' : Fin m → Fin d} {j : Fin m} {w : List (Arrival ℕ ℕ)} {v : ℕ}

private theorem writer_last (v : ℕ) : (writer v).lastWrite 0 = some v := by
  cases v <;> simp [writer, Txn.lastWrite, Txn.bufAux]

private theorem writer_chain : ((ofTrace (chain d)).writer? 0 v).isSome ↔ v < d := by
  simp [writer?_ofTrace_isSome_iff, chain, writer_last]

private theorem noBlindOverwrite_chain (d : ℕ) : Admissible.noBlindOverwrite (chain d) := by
  induction d with
  | zero => exact Admissible.noBlindOverwrite_nil
  | succ d ih =>
    have he : chain (d + 1) = chain d ++ [⟨0, writer d⟩] := by
      simp [chain, List.range_succ]
    rw [he]
    cases d with
    | zero => exact append_first ih (fun _ h => absurd h List.not_mem_nil)
    | succ d =>
      exact append_update ih (writer_chain.mpr (Nat.lt_succ_self d))
        (fun h => Nat.lt_irrefl _ (writer_chain.mp h))

/-- The readers add no version. Each read therefore has all earlier versions in its window. -/
private theorem updateStale_append (h : ∀ a ∈ w, ∃ v : Fin d, a.txn = read v.val) :
    Admissible.updateStale d (chain d ++ w) := by
  have ha : Admissible.noBlindOverwrite (chain d ++ w) := by
    refine append_readers (noBlindOverwrite_chain d) ?_
    intro a ha
    obtain ⟨v, he⟩ := h a ha
    rw [he]
    refine ⟨rfl, rfl, ?_⟩
    intro kv hkv
    obtain rfl : kv = (0, v.val) := List.mem_singleton.mp hkv
    exact writer_chain.mpr v.isLt
  have hlen (k : ℕ) : (versions (chain d ++ w) k).length ≤ d := by
    clear ha
    induction w using List.reverseRecOn with
    | nil =>
      rw [List.append_nil, versions]
      refine (List.length_filterMap_le _ _).trans ?_
      simp [chain]
    | append_singleton w a ih =>
      obtain ⟨v, he⟩ := h a (by simp)
      rw [← List.append_assoc, versions_concat, he]
      exact ih (fun b hb => h b (List.mem_append_left _ hb))
  refine ⟨ha, ?_⟩
  intro p a hp kv hkv
  have hpl := (List.prefix_append p [a]).trans hp
  have hle : (versions p kv.1).length ≤ d :=
    ((List.reverse_suffix.mpr hpl).sublist.filterMap _).length_le.trans (hlen kv.1)
  rw [List.take_of_length_le hle]
  exact mem_versions.mpr (writer?_ofTrace_isSome_iff.mp (ha.1.2.2 p a hp kv hkv))

private theorem mem_input_readers {a : Arrival ℕ ℕ}
    (ha : a ∈ readers 1 (fun j => read (g j).val)) : ∃ v : Fin d, a.txn = read v.val := by
  obtain ⟨j, rfl⟩ := mem_readers.mp ha
  exact ⟨g j, rfl⟩

/-- Each choice of versions gives an input without blind overwrites and with staleness `d`. -/
theorem updateStale_input (g : Fin m → Fin d) : Admissible.updateStale d (input g) :=
  updateStale_append fun _ => mem_input_readers

/-- Each probe of a written value preserves both input conditions. -/
theorem updateStale_probe (g : Fin m → Fin d) (j : Fin m) (v : Fin d) :
    Admissible.updateStale d (input g ++ probe j v) := by
  rw [input, List.append_assoc]
  refine updateStale_append ?_
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact mem_input_readers ha
  · obtain rfl := List.mem_singleton.mp ha
    exact ⟨v, rfl⟩

/-- The chain and `m` reader sessions use one key and `d` values at most. -/
theorem within_input (g : Fin m → Fin d) (hk : 1 ≤ K) (hv : d ≤ V) :
    SI.Within d K V (m + 1) (input g) := by
  refine ⟨updateStale_input g, fun a ha => ?_⟩
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨v, hv', rfl⟩ := List.mem_map.mp ha
    have := List.mem_range.mp hv'
    cases v <;> simp [writer] <;> omega
  · obtain ⟨j, rfl⟩ := mem_readers.mp ha
    have := (g j).isLt
    simp [read]
    omega

private theorem sid_chain (a : Arrival ℕ ℕ) (ha : a ∈ chain d) : a.sid = 0 := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  rfl

private theorem sid_lt_chain (a : Arrival ℕ ℕ) (ha : a ∈ chain d) : a.sid < 1 :=
  Nat.lt_one_iff.mpr (sid_chain a ha)

private theorem cases_chain {t : TxnId} (ht : t ∈ ofTrace (chain d)) :
    ∃ v, t = ⟨0, v⟩ ∧ (ofTrace (chain d)).txn t = writer v := by
  obtain ⟨v, hv, rfl⟩ := (mem_iff_of_session_zero sid_chain).mp ht
  exact ⟨v, rfl, by rw [txn_of_session_zero sid_chain hv]; simp [chain]⟩

private theorem indexed_probe (g : Fin m → Fin d) (j : Fin m) (v : Fin d) :
    IndexedWrites (ofTrace (input g ++ probe j v)) := by
  refine IndexedWrites.probe ?_ sid_lt_chain (fun _ => rfl) rfl j
  intro t k h
  obtain ⟨u, rfl, he⟩ := cases_chain (mem_of_toAbs_writes h)
  rw [toAbs_writes_iff, he] at h
  have hk : k = 0 := by
    cases u <;> exact List.mem_singleton.mp h
  subst k
  exact ⟨rfl, by rw [he]; exact writer_last u⟩

/-- A probe of a version before the first version that the session read violates CC. -/
private theorem not_cc_probe {u : Fin d} (hlt : u.val < (g j).val) :
    ¬ ofTrace (input g ++ probe j u) ⊨ .cc :=
  not_cc_of_decrease (k := 0) [] (indexed_probe g j u)
    (updateStale_probe g j u).1.writerFirst.readsResolved (session_probe sid_lt_chain _ j _)
    List.mem_cons_self List.mem_cons_self hlt

/-- Writer `v` has rank `3 * v`. Two reads of `v` in one session use the next two ranks. -/
private def rank (g : Fin m → Fin d) : ℕ → ℕ → ℕ
  | 0, p => 3 * p
  | z + 1, p => if h : z < m then 3 * (g ⟨z, h⟩).val + 1 + p else p

private theorem rank_read (g : Fin m → Fin d) (z : Fin m) (p : ℕ) :
    rank g (1 + z.val) p = 3 * (g z).val + 1 + p := by
  rw [Nat.add_comm 1]
  simp [rank, z.isLt]

/-- A session can read the same version twice in a serial order. -/
private theorem ser_repeat (g : Fin m → Fin d) (j : Fin m) :
    ofTrace (input g ++ probe j (g j)) ⊨ .ser := by
  have hzero (p : ℕ) : rank g 0 p = 3 * p := rfl
  refine ser_of_rank (indexed_probe g j (g j)) (rank g) ?_ ?_
  · intro s x y hxy
    cases s with
    | zero => simp only [hzero]; omega
    | succ s => simp only [rank]; split_ifs <;> omega
  intro t ht k v hr
  unfold input probe at ht hr
  rcases cases_readers sid_lt_chain ht with ⟨ht, he⟩ | ⟨z, rfl, he⟩ | ⟨rfl, he⟩
  · obtain ⟨p, rfl, hw⟩ := cases_chain ht
    rw [he, hw] at hr
    cases p with
    | zero => exact absurd hr List.not_mem_nil
    | succ p =>
      obtain ⟨rfl, rfl⟩ : k = 0 ∧ v = p := Prod.mk.inj (List.mem_singleton.mp hr)
      simp only [rank]
      refine ⟨by omega, ?_⟩
      intro u hu hne _
      have : u ≠ v + 1 := fun e => hne (by rw [e])
      omega
  · rw [he] at hr
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ v = (g z).val := Prod.mk.inj (List.mem_singleton.mp hr)
    simp only [rank_read, hzero]
    exact ⟨by omega, fun u hu _ _ => by omega⟩
  · rw [he] at hr
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ v = (g j).val := Prod.mk.inj (List.mem_singleton.mp hr)
    simp only [rank_read, hzero]
    exact ⟨by omega, fun u hu _ _ => by omega⟩

private theorem distinguishable_of_lt (hi : Level.cc ≤ I) (h : (g j).val < (g' j).val) :
    Distinguishable I (Admissible.updateStale d) (input g) (input g') := by
  refine ⟨probe j (g j), updateStale_probe _ _ _, updateStale_probe _ _ _, fun he => ?_⟩
  exact not_cc_probe h ((he.mp ((ser_repeat g j).mono (Level.le_ser I))).mono hi)

/-- From CC through SER, the probe repeats the earlier of two different versions. -/
theorem distinguishable (hi : Level.cc ≤ I) (hne : g ≠ g') :
    Distinguishable I (Admissible.updateStale d) (input g) (input g') := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with h | h
  · exact distinguishable_of_lt hi h
  · exact distinguishable_symm (distinguishable_of_lt hi h)

end Sessions

/--
For CC through SER, let the checker be correct on `updateStale d`.
Assume `1 ≤ K` and `d ≤ V`. A code of `b` bits for its states on `SI.Within d K V S`
must give at least `d ^ (S - 1)` different codes.
-/
theorem pow_le_two_pow_updateStale (hi : Level.cc ≤ I) {C : OnlineChecker ℕ ℕ} {b : ℕ}
    (hk : 1 ≤ K) (hv : d ≤ V) (hc : C.Monitors I (Admissible.updateStale d))
    (hb : C.UsesBits (SI.Within d K V S) b) : d ^ (S - 1) ≤ 2 ^ b := by
  cases S with
  | zero =>
    rw [show 0 - 1 = 0 by rfl, Nat.pow_zero]
    exact Nat.two_pow_pos b
  | succ m =>
    have h := hc.card_le_two_pow_of_distinguishable (Sessions.input (m := m) (d := d))
      (fun g => Sessions.within_input g hk hv) (fun _ _ h => Sessions.distinguishable hi h) hb
    simpa only [Fintype.card_fun, Fintype.card_fin, Nat.add_sub_cancel] using h

/--
For CC through SER, let the checker be correct on `updateStale d`.
Assume `1 ≤ K` and `d ≤ V`. Its states on `SI.Within d K V S` require at least
`(S - 1) * Nat.log 2 d` bits.
-/
theorem needsBits_updateStale (hi : Level.cc ≤ I) (d K V S : ℕ) (hk : 1 ≤ K) (hv : d ≤ V) :
    NeedsBits I (Admissible.updateStale d) (SI.Within d K V S) ((S - 1) * Nat.log 2 d) := by
  intro C hc b hb
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  refine (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    (le_trans ?_ (pow_le_two_pow_updateStale hi hk hv hc hb))
  rw [Nat.mul_comm, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hd.ne') _

/-! ### One choice per key in each session other than its writer -/

namespace Subsets

variable {R R' : Fin K → Fin (S - 1) → Bool} {i : Fin K} {j : Fin (S - 1)}

/-- Number the sessions other than the writer of key `i` in increasing order. -/
def slot (i : Fin K) (j : Fin (S - 1)) : Fin S :=
  ⟨if j.val < i.val then j.val else j.val + 1, by split <;> omega⟩

private theorem slot_ne (i : Fin K) (j : Fin (S - 1)) : (slot i j).val ≠ i.val := by
  unfold slot
  dsimp
  split <;> omega

private theorem slot_inj (i : Fin K) : Function.Injective (slot (S := S) i) := by
  intro j z he
  have := congrArg Fin.val he
  simp only [slot] at this
  apply Fin.ext
  split_ifs at this <;> omega

/-- Session `s` reads the newest versions of the keys in this list. -/
def keys (R : Fin K → Fin (S - 1) → Bool) (s : Fin S) : List ℕ :=
  ((List.finRange K).filter fun i =>
    (List.finRange (S - 1)).any fun j => slot i j == s && R i j).map Fin.val

private theorem mem_keys {k : ℕ} {s : Fin S} :
    k ∈ keys R s ↔ ∃ i : Fin K, (∃ j, slot i j = s ∧ R i j = true) ∧ i.val = k := by
  simp [keys]

/-- Each key has its own writer session. All sessions can read keys of other writers. -/
def input (S : ℕ) (R : Fin K → Fin (S - 1) → Bool) : List (Arrival ℕ ℕ) :=
  writers K ++ readers 0 (fun s : Fin S => readOnes (keys R s))

/-- The session for entry `(i, j)` reads version 0 of key `i`. -/
def probe (i : Fin K) (j : Fin (S - 1)) : List (Arrival ℕ ℕ) :=
  [⟨0 + (slot i j).val, ⟨[.read i.val 0]⟩⟩]

private theorem noBlind_input (R : Fin K → Fin (S - 1) → Bool) :
    Admissible.noBlindOverwrite (input S R) := by
  refine append_readers (noBlindOverwrite_writers K) ?_
  intro a ha
  obtain ⟨s, rfl⟩ := mem_readers.mp ha
  obtain ⟨hw, hc, hr⟩ := readOnes_spec (keys R s)
  refine ⟨hw, hc, ?_⟩
  simp only [hr, List.forall_mem_map, writer_writers]
  intro k hk
  obtain ⟨p, -, rfl⟩ := mem_keys.mp hk
  exact ⟨p.isLt, le_rfl⟩

private theorem fresh (R : Fin K → Fin (S - 1) → Bool) : Fresh 1 (input S R) := by
  refine (fresh_readers ?_).1
  intro a ha
  obtain ⟨s, rfl⟩ := mem_readers.mp ha
  refine ⟨keys R s, rfl, ?_⟩
  intro k hk
  obtain ⟨p, -, rfl⟩ := mem_keys.mp hk
  exact p.isLt

/-- Every subset choice satisfies every level before the probe. -/
theorem sat_input (I : Level) (R : Fin K → Fin (S - 1) → Bool) : ofTrace (input S R) ⊨ I :=
  sat_of_fresh_one I (noBlind_input R).1.1 (fresh R)

/-- With one writer session per key and at least two values, the input meets the limits. -/
theorem within_input (R : Fin K → Fin (S - 1) → Bool)
    (hd : 2 ≤ d) (hs : K ≤ S) (hv : 2 ≤ V) : SI.Within d K V S (input S R) := by
  refine ⟨⟨noBlind_input R, (fresh R).mono (by omega)⟩, fun a ha => ?_⟩
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨k, hk, rfl | rfl⟩ := mem_writers.mp ha <;> simp <;> omega
  · obtain ⟨s, rfl⟩ := mem_readers.mp ha
    refine ⟨by simp, ?_⟩
    intro o ho
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ho
    obtain ⟨p, -, rfl⟩ := mem_keys.mp hk
    exact ⟨p.isLt, hv⟩

private theorem versions_writers {k : ℕ} (hk : k < K) : versions (writers K) k = [1, 0] := by
  induction K with
  | zero => omega
  | succ K ih =>
    rw [writers_succ, pair, List.append_cons, versions_concat, versions_concat]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | h
    · have he : versions (writers k) k = [] := by
        by_contra hn
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hn
        have := writer_writers.mp (writer?_ofTrace_isSome_iff.mpr (mem_versions.mp hv))
        omega
      simp [Txn.lastWrite, Txn.bufAux, he]
    · simp [Txn.lastWrite, Txn.bufAux, Function.update_of_ne h.ne, ih h]

private theorem versions_input (R : Fin K → Fin (S - 1) → Bool) (i : Fin K) :
    versions (input S R) i.val = [1, 0] := by
  suffices ∀ w : List (Arrival ℕ ℕ), (∀ a ∈ w, a.txn.writeKeys = []) →
      versions (writers K ++ w) i.val = [1, 0] by
    apply this
    intro a ha
    obtain ⟨s, rfl⟩ := mem_readers.mp ha
    exact (readOnes_spec _).1
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro _
    rw [List.append_nil]
    exact versions_writers i.isLt
  | append_singleton w a ih =>
    intro h
    have hw : ¬ a.txn.Writes i.val := by simp [Txn.Writes, h a (by simp)]
    rw [← List.append_assoc, versions_concat, Txn.lastWrite_eq_none.mpr hw]
    exact ih (fun b hb => h b (List.mem_append_left _ hb))

private theorem update_probe (hd : 2 ≤ d) (R : Fin K → Fin (S - 1) → Bool)
    (i : Fin K) (j : Fin (S - 1)) : Admissible.updateStale d (input S R ++ probe i j) := by
  constructor
  · refine append_readers (noBlind_input R) ?_
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    refine ⟨rfl, rfl, ?_⟩
    intro kv hkv
    obtain rfl : kv = (i.val, 0) := List.mem_singleton.mp hkv
    rw [writer?_ofTrace_isSome_iff, ← mem_versions, versions_input]
    simp
  · refine fresh_concat.mpr ⟨(fresh R).mono (by omega), ?_⟩
    intro kv hkv
    obtain rfl : kv = (i.val, 0) := List.mem_singleton.mp hkv
    rw [versions_input, List.take_of_length_le hd]
    simp

/-- The probe stays within the name and staleness limits for either choice. -/
theorem within_probe (R : Fin K → Fin (S - 1) → Bool) (i : Fin K) (j : Fin (S - 1))
    (hd : 2 ≤ d) (hs : K ≤ S) (hv : 2 ≤ V) : SI.Within d K V S (input S R ++ probe i j) := by
  refine ⟨update_probe hd R i j, namesBelow_concat.mpr ⟨(within_input R hd hs hv).2, ?_, ?_⟩⟩
  · simp
  · intro o ho
    obtain rfl : o = Op.read i.val 0 := List.mem_singleton.mp ho
    exact ⟨i.isLt, by change 0 < V; omega⟩

private theorem writes {t : TxnId} {k : ℕ}
    (h : (ofTrace (input S R ++ probe i j)).toAbs.Writes t k) :
    t.sid = k ∧ ((ofTrace (input S R ++ probe i j)).txn t).lastWrite k = some t.idx ∧
      t.idx ≤ 1 := by
  have ht := mem_of_toAbs_writes h
  rw [toAbs_writes_iff, Txn.Writes] at h
  unfold input probe at ht h ⊢
  rcases cases_append_readers ht with ⟨ht, he⟩ | ⟨z, _, he⟩ | ⟨_, he⟩
  · obtain ⟨-, ht⟩ := cases_writers ht
    rcases ht with ⟨hi, hw⟩ | ⟨hi, hw⟩ <;> rw [he, hw] at h <;>
      obtain rfl : k = t.sid := List.mem_singleton.mp h <;>
      rw [he, hw] <;> simp [hi, Txn.lastWrite, Txn.bufAux]
  · rw [he, (readOnes_spec _).1] at h
    contradiction
  · rw [he] at h
    contradiction

private theorem indexed (R : Fin K → Fin (S - 1) → Bool) (i : Fin K) (j : Fin (S - 1)) :
    IndexedWrites (ofTrace (input S R ++ probe i j)) :=
  fun _ _ h => ⟨(writes h).1, (writes h).2.1⟩

private theorem not_cc (h : R i j = true) : ¬ ofTrace (input S R ++ probe i j) ⊨ .cc := by
  refine not_cc_of_decrease (s := 0 + (slot i j).val) (k := i.val)
    (x := readOnes (keys R (slot i j))) (b := ⟨[.read i.val 0]⟩)
    ((ofTrace (writers K)).session (0 + (slot i j).val)) (indexed R i j)
    (update_probe le_rfl R i j).1.writerFirst.readsResolved ?_ ?_ List.mem_cons_self Nat.zero_lt_one
  · rw [input, probe, session_ofTrace_append, session_ofTrace_append, session_readers]
    simp [session_ofTrace]
  · rw [(readOnes_spec _).2.2]
    exact List.mem_map.mpr ⟨i.val, mem_keys.mpr ⟨i, ⟨j, rfl, h⟩, rfl⟩, rfl⟩

/-- The number of writers before the reader in session `s`. -/
private def offset (K s : ℕ) := ((ofTrace (writers K)).session s).length

private theorem length_eq_offset (K s : ℕ) :
    ((ofTrace (writers K)).session s).length = offset K s := rfl

private theorem offset_eq {s : ℕ} (hs : s < K) : offset K s = 2 := by
  rw [offset, session_writers hs]
  rfl

private theorem offset_le (K s : ℕ) : offset K s ≤ 2 := by
  by_cases hs : s < K
  · exact (offset_eq hs).le
  have he : (ofTrace (writers K)).session s = [] := by
    by_contra hn
    obtain ⟨a, ha, he⟩ := session_ofTrace_ne_nil_iff.mp hn
    exact hs (he ▸ sid_writers a ha)
  simp [offset, he]

/-- Put the two readers in the probe session just before the second writer of the probe key. -/
private def rank (i : Fin K) (j : Fin (S - 1)) (s p : ℕ) : ℕ :=
  if p < offset K s then 5 * p + (if s = i.val then 3 else 0)
  else (if s = (slot i j).val then 6 else 9) + (p - offset K s)

private theorem ser (h : R i j = false) : ofTrace (input S R ++ probe i j) ⊨ .ser := by
  have hn := slot_ne i j
  refine ser_of_rank (indexed R i j) (rank i j) ?_ ?_
  · intro s x y hxy
    have := offset_le K s
    unfold rank
    split_ifs <;> omega
  intro t ht k v hr
  unfold input probe at ht hr
  rcases cases_append_readers ht with ⟨ht, he⟩ | ⟨z, rfl, he⟩ | ⟨rfl, he⟩
  · obtain ⟨hs, ⟨_, hw⟩ | ⟨hi, hw⟩⟩ := cases_writers ht
    · rw [he, hw] at hr
      exact absurd hr List.not_mem_nil
    rw [he, hw] at hr
    obtain ⟨rfl, rfl⟩ : k = t.sid ∧ v = 0 := Prod.mk.inj (List.mem_singleton.mp hr)
    refine ⟨by simp [rank, offset_eq hs, hi], ?_⟩
    intro u hu hne hu'
    have : u ≤ 1 := (writes hu').2.2
    exact absurd (by rw [show u = t.idx by omega]) hne
  · rw [he, (readOnes_spec _).2.2] at hr
    obtain ⟨k', hk, he'⟩ := List.mem_map.mp hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
    obtain ⟨p, ⟨q, rfl, hp⟩, rfl⟩ := mem_keys.mp hk
    have hne : p.val ≠ i.val ∨ (slot p q).val ≠ (slot i j).val := by
      by_contra! hh
      obtain rfl := Fin.ext hh.1
      obtain rfl := slot_inj p (Fin.ext hh.2)
      simp_all
    constructor
    · simp only [Nat.zero_add, length_eq_offset, rank, offset_eq p.isLt]
      split_ifs <;> omega
    · intro u hu _ hu'
      exact absurd (show u ≤ 1 from (writes hu').2.2) (Nat.not_le.mpr hu)
  · rw [he] at hr
    obtain ⟨rfl, rfl⟩ : k = i.val ∧ v = 0 := Prod.mk.inj (List.mem_singleton.mp hr)
    constructor
    · simp only [Nat.zero_add, length_eq_offset, rank, offset_eq i.isLt]
      split_ifs <;> omega
    · intro u hu _ hu'
      have : u ≤ 1 := (writes hu').2.2
      simp only [Nat.zero_add, length_eq_offset, rank, offset_eq i.isLt]
      split_ifs <;> omega

/-- From CC through SER the probe succeeds exactly when the session did not read key `i`. -/
theorem sat_probe_iff (hi : Level.cc ≤ I) (R : Fin K → Fin (S - 1) → Bool)
    (i : Fin K) (j : Fin (S - 1)) : ofTrace (input S R ++ probe i j) ⊨ I ↔ R i j = false := by
  refine ⟨fun hs => ?_, fun h => (ser h).mono (Level.le_ser I)⟩
  cases h : R i j with
  | false => rfl
  | true => exact absurd (hs.mono hi) (not_cc h)

/-- With staleness at least two, a probe distinguishes any two different subsets. -/
theorem distinguishable (hi : Level.cc ≤ I) (hd : 2 ≤ d) (hne : R ≠ R') :
    Distinguishable I (Admissible.updateStale d) (input S R) (input S R') := by
  obtain ⟨i, hi'⟩ := Function.ne_iff.mp hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi'
  refine ⟨probe i j, update_probe hd R i j, update_probe hd R' i j, ?_⟩
  rw [sat_probe_iff hi, sat_probe_iff hi]
  cases h : R i j <;> cases h' : R' i j <;> simp_all

end Subsets

/--
For CC through SER, let the checker be correct on `updateStale d`.
If `K ≤ S`, `2 ≤ d` and `2 ≤ V`, its states on `SI.Within d K V S` need at least
`2 ^ (K * (S - 1))` different codes.
-/
theorem two_pow_le_two_pow_updateStale (hi : Level.cc ≤ I) {C : OnlineChecker ℕ ℕ} {b : ℕ}
    (hd : 2 ≤ d) (hs : K ≤ S) (hv : 2 ≤ V) (hc : C.Monitors I (Admissible.updateStale d))
    (hb : C.UsesBits (SI.Within d K V S) b) : 2 ^ (K * (S - 1)) ≤ 2 ^ b := by
  have h := hc.card_le_two_pow_of_distinguishable (Subsets.input (K := K) S)
    (fun R => Subsets.within_input R hd hs hv) (fun _ _ h => Subsets.distinguishable hi hd h) hb
  rw [Nat.mul_comm, Nat.pow_mul]
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using h

/--
For CC through SER, let the checker be correct on `updateStale d`.
If `K ≤ S`, `2 ≤ d` and `2 ≤ V`, its states on `SI.Within d K V S` need at least
one bit per key for each session other than its writer.
-/
theorem needsBits_subsets (hi : Level.cc ≤ I) (hd : 2 ≤ d) (hs : K ≤ S) (hv : 2 ≤ V) :
    NeedsBits I (Admissible.updateStale d) (SI.Within d K V S) (K * (S - 1)) :=
  fun _ hc _ hb => (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    (two_pow_le_two_pow_updateStale hi hd hs hv hc hb)

/--
For CC through SER, let the checker be correct on `updateStale d`.
If `K ≤ S`, `d ≤ 3` and `d ≤ V`, its states on `SI.Within d K V S` require at least
`K * ((S - 1) * Nat.log 2 d)` bits.
-/
theorem needsBits_updateStale_keys (hi : Level.cc ≤ I) (hd : d ≤ 3) (hs : K ≤ S) (hv : d ≤ V) :
    NeedsBits I (Admissible.updateStale d) (SI.Within d K V S)
      (K * ((S - 1) * Nat.log 2 d)) := by
  intro C hc b hb
  by_cases h : 2 ≤ d
  · have hl : Nat.log 2 d ≤ 1 := (Nat.log_mono_right hd).trans (by decide)
    have hm := Nat.mul_le_mul_left K (Nat.mul_le_mul_left (S - 1) hl)
    rw [Nat.mul_one] at hm
    exact hm.trans (needsBits_subsets hi h hs (h.trans hv) C hc b hb)
  · simp [Nat.log_of_lt (Nat.lt_of_not_ge h)]

end Optimal.LowerBound

end IsolationMonitoring
