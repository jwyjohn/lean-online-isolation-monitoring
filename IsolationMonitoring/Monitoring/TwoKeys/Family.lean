module

public import IsolationMonitoring.Monitoring.Trace
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.Nat.Find

/-!
# A family of inputs with two keys and two sessions

This file defines a family of inputs for the space lower bound of an online checker. Three
parameters have constant bounds: at most two keys, at most two sessions, and at most two
operations in each transaction. The number of transactions and the number of different values
grow with `N`.

Session 0 has the writers `W_0, .., W_N`. The writer `W_i` writes the value `i` to key 0. The
writer `W_0` also writes the value `0` to key 1. For `i ≥ 1`, the writer `W_i` also writes the
value `i` to key 1 if and only if the bit `b i` is `true`.

For each `p < N`, one reader in session 1 is a continuation. It reads the value `p + 1` of key 0.
Then it reads the last value of key 1 before `W_{p+1}`. There are two cases:

* `W_{p+1}` writes key 1. The reader reads from `W_{p+1}`, and then it reads an old value. This
  violates each level.
* `W_{p+1}` does not write key 1. The reader sees the state immediately after `W_{p+1}`. The
  history satisfies each level.

## Main definitions

* `TwoKeys.Small`: the writer-first inputs in which each key and each session is 0 or 1. Each
  transaction has at most two operations.
* `TwoKeys.Bounded N`: the inputs with at most `N + 2` transactions and with values at most `N`.
* `TwoKeys.writer b i`: the transaction `W_i` for the bits `b`.
* `TwoKeys.writers b N`: the arrivals `W_0, .., W_N`.
* `TwoKeys.reader i j`: the reader of the value `i` of key 0 and the value `j` of key 1.
* `TwoKeys.lastY b n`: the last value of key 1 after the writers `W_0, .., W_n`.

## Main statements

* `TwoKeys.small_writers_reader`, `TwoKeys.bounded_writers_reader`: for `p < N`, the input with the
  reader is small and bounded.
* `TwoKeys.ops_writers_le`: the input `writers b N` has at most `2 * (N + 1)` operations.
* `TwoKeys.sat_writers_reader_iff`: for `p < N`, the history with the reader satisfies a level if
  and only if the bit of `W_{p+1}` is `false`.
-/

@[expose] public section

namespace IsolationMonitoring.TwoKeys

open History

/--
The small inputs. A small input satisfies `Admissible.writerFirst`. Each session is 0 or 1, and
each key is 0 or 1. Each transaction has at most two operations. The empty input is small.
-/
def Small (l : List (Arrival ℕ ℕ)) : Prop :=
  Admissible.writerFirst l ∧
    ∀ a ∈ l, a.sid < 2 ∧ a.txn.ops.length ≤ 2 ∧ ∀ o ∈ a.txn.ops, o.key < 2

/-- The inputs with at most `N + 2` transactions and with values that are at most `N`. -/
def Bounded (N : ℕ) (l : List (Arrival ℕ ℕ)) : Prop :=
  l.length ≤ N + 2 ∧ ∀ a ∈ l, ∀ o ∈ a.txn.ops, o.val ≤ N

/-- The writer `W_i`: it writes `i` to key 0. If `i = 0` or `b i`, it also writes `i` to key 1. -/
def writer (b : ℕ → Bool) (i : ℕ) : Txn ℕ ℕ :=
  ⟨if i = 0 ∨ b i = true then [.write 0 i, .write 1 i] else [.write 0 i]⟩

/-- The arrivals of the writers `W_0, .., W_N` in session 0. -/
def writers (b : ℕ → Bool) (N : ℕ) : List (Arrival ℕ ℕ) :=
  (List.range (N + 1)).map fun i => ⟨0, writer b i⟩

/-- The reader in session 1: it reads the value `i` of key 0 and then the value `j` of key 1. -/
def reader (i j : ℕ) : Arrival ℕ ℕ := ⟨1, ⟨[.read 0 i, .read 1 j]⟩⟩

/--
The last value of key 1 after the writers `W_0, .., W_n`. It is the largest position `i ≤ n` with
`b i`, or 0 if no such position exists.
-/
def lastY (b : ℕ → Bool) (n : ℕ) : ℕ := Nat.findGreatest (fun i => b i = true) n

variable {b b' : ℕ → Bool} {N i j n p k v : ℕ} {l₁ l₂ : List (Arrival ℕ ℕ)}

/-! ### The transactions -/

theorem writer_lastWrite_zero (b : ℕ → Bool) (i : ℕ) : (writer b i).lastWrite 0 = some i := by
  unfold writer
  split <;> simp [Txn.lastWrite, Txn.bufAux]

theorem writer_lastWrite_one (b : ℕ → Bool) (i : ℕ) :
    (writer b i).lastWrite 1 = if i = 0 ∨ b i = true then some i else none := by
  unfold writer
  split <;> simp [Txn.lastWrite, Txn.bufAux]

/-- If `i = 0` or `b i`, then `W_i` writes the value `i` to key 1. -/
theorem writer_lastWrite_one_of (h : i = 0 ∨ b i = true) : (writer b i).lastWrite 1 = some i := by
  rw [writer_lastWrite_one]
  simp [h]

/-- Each last write of `W_i` has the value `i`. -/
theorem eq_of_writer_lastWrite (h : (writer b i).lastWrite k = some v) : v = i := by
  unfold writer at h
  split at h <;> simp only [Txn.lastWrite, Txn.bufAux, Function.update_apply] at h <;>
    split_ifs at h <;> simp_all

theorem writer_extReads (b : ℕ → Bool) (i : ℕ) : (writer b i).extReads = [] := by
  unfold writer
  split <;> rfl

theorem writer_intConsistent (b : ℕ → Bool) (i : ℕ) : (writer b i).IntConsistent := by
  unfold writer
  split <;> rfl

theorem writer_size_le (b : ℕ → Bool) (i : ℕ) : (writer b i).size ≤ 2 := by
  unfold writer Txn.size
  split <;> simp

/-- Each operation of `W_i` has the key 0 or 1 and the value `i`. -/
theorem writer_ops {o : Op ℕ ℕ} (h : o ∈ (writer b i).ops) : o.key < 2 ∧ o.val = i := by
  unfold writer at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with rfl | rfl <;> simp
  · subst h
    simp

/-- The writer `W_i` depends only on the bit `b i`. -/
theorem writer_congr (h : b i = b' i) : writer b i = writer b' i := by
  simp [writer, h]

theorem reader_lastWrite (i j k : ℕ) : (reader i j).txn.lastWrite k = none := rfl

theorem reader_extReads (i j : ℕ) : (reader i j).txn.extReads = [(0, i), (1, j)] := rfl

theorem reader_intConsistent (i j : ℕ) : (reader i j).txn.IntConsistent := rfl

/-! ### The last value of key 1 -/

theorem lastY_succ (b : ℕ → Bool) (n : ℕ) :
    lastY b (n + 1) = if b (n + 1) = true then n + 1 else lastY b n :=
  Nat.findGreatest_succ _

theorem lastY_le (b : ℕ → Bool) (n : ℕ) : lastY b n ≤ n := Nat.findGreatest_le n

/-- The writer with the index `lastY b n` writes key 1. -/
theorem lastY_writes (b : ℕ → Bool) (n : ℕ) : lastY b n = 0 ∨ b (lastY b n) = true :=
  or_iff_not_imp_left.mpr (Nat.findGreatest_of_ne_zero rfl)

/-- The value `lastY b n` depends only on the bits `b 1, .., b n`. -/
theorem lastY_congr (h : ∀ k, 1 ≤ k → k ≤ n → b k = b' k) : lastY b n = lastY b' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lastY_succ, lastY_succ, h (n + 1) (Nat.succ_pos n) (Nat.le_refl _),
      ih fun k h₁ h₂ => h k h₁ (Nat.le_succ_of_le h₂)]

/-! ### The writers -/

theorem mem_writers {a : Arrival ℕ ℕ} : a ∈ writers b N ↔ ∃ i ≤ N, a = ⟨0, writer b i⟩ := by
  simp only [writers, List.mem_map, List.mem_range, Nat.lt_succ_iff]
  exact exists_congr fun i => and_congr_right fun _ => eq_comm

theorem length_writers (b : ℕ → Bool) (N : ℕ) : (writers b N).length = N + 1 := by
  simp [writers]

theorem writers_succ (b : ℕ → Bool) (n : ℕ) :
    writers b (n + 1) = writers b n ++ [⟨0, writer b (n + 1)⟩] := by
  simp [writers, List.range_succ]

theorem writers_prefix (h : n ≤ N) : writers b n <+: writers b N := by
  refine List.IsPrefix.map _ ?_
  simpa only [List.take_range, Nat.min_eq_left (Nat.succ_le_succ h)] using
    List.take_prefix (n + 1) (List.range (N + 1))

/-- The input `writers b N` depends only on the bits `b 1, .., b N`. -/
theorem writers_congr (h : ∀ k, 1 ≤ k → k ≤ N → b k = b' k) : writers b N = writers b' N := by
  refine List.map_congr_left fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp [writer]
  · rw [writer_congr (h i hpos (Nat.lt_succ_iff.mp (List.mem_range.mp hi)))]

/-- In the input `writers b N`, the writer `W_i` arrives before the writer `W_j` if `i < j` and
`j ≤ N`. -/
theorem pair_sublist_writers (hij : i < j) (hj : j ≤ N) :
    [(⟨0, writer b i⟩ : Arrival ℕ ℕ), ⟨0, writer b j⟩].Sublist (writers b N) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  refine List.Sublist.trans ?_ (writers_prefix hj).sublist
  rw [writers_succ]
  exact List.Sublist.append (l₁ := [_]) (r₁ := [_])
    (List.singleton_sublist.mpr (mem_writers.mpr ⟨i, by omega, rfl⟩)) (List.Sublist.refl _)

theorem writers_noReads (b : ℕ → Bool) (N : ℕ) :
    ∀ a ∈ writers b N, a.txn.IntConsistent ∧ a.txn.extReads = [] := by
  intro a ha
  obtain ⟨i, -, rfl⟩ := mem_writers.mp ha
  exact ⟨writer_intConsistent b i, writer_extReads b i⟩

/-- The history of the writers is differentiated. -/
theorem writers_differentiated (b : ℕ → Bool) (N : ℕ) :
    (ofTrace (writers b N)).Differentiated := by
  rw [differentiated_ofTrace_iff, writers, List.pairwise_map]
  refine List.Pairwise.imp (fun {i j} hij k v hi hj => ?_) List.pairwise_lt_range
  have h₁ := eq_of_writer_lastWrite hi
  have h₂ := eq_of_writer_lastWrite hj
  omega

/-- After the writers `W_0, .., W_n`, the store has the value `n` for key 0. -/
theorem applyAll_writers_zero (b : ℕ → Bool) (n : ℕ) :
    applyAll Store.empty ((writers b n).map Arrival.txn) 0 = some n := by
  cases n with
  | zero => simp [writers, applyAll, Txn.apply, writer_lastWrite_zero]
  | succ n =>
    rw [writers_succ, List.map_append, applyAll_append]
    simp [applyAll, Txn.apply, writer_lastWrite_zero]

/-- After the writers `W_0, .., W_n`, the store has the value `lastY b n` for key 1. -/
theorem applyAll_writers_one (b : ℕ → Bool) (n : ℕ) :
    applyAll Store.empty ((writers b n).map Arrival.txn) 1 = some (lastY b n) := by
  induction n with
  | zero => simp [writers, applyAll, Txn.apply, writer_lastWrite_one, lastY]
  | succ n ih =>
    rw [writers_succ, List.map_append, applyAll_append]
    change ((writer b (n + 1)).lastWrite 1).or
      (applyAll Store.empty ((writers b n).map Arrival.txn) 1) = some (lastY b (n + 1))
    rw [ih, writer_lastWrite_one, lastY_succ]
    by_cases h : b (n + 1) = true <;> simp [h]

/-! ### The inputs are small and bounded -/

theorem writerFirst_writers (b : ℕ → Bool) (N : ℕ) : Admissible.writerFirst (writers b N) :=
  Admissible.writerFirst_of_extReads_eq_nil (writers_differentiated b N) (writers_noReads b N)

/-- For `p < N`, the writers and the reader are a writer-first input. -/
theorem writerFirst_writers_reader (h : p < N) :
    Admissible.writerFirst (writers b N ++ [reader (p + 1) (lastY b p)]) := by
  refine Admissible.writerFirst_concat_iff.mpr ⟨writerFirst_writers b N, ?_, rfl, ?_⟩
  · exact differentiated_ofTrace_concat_iff.mpr
      ⟨writers_differentiated b N, fun _ _ k v _ => by simp [reader_lastWrite]⟩
  · intro kv hkv
    have hle := lastY_le b p
    refine writer?_ofTrace_isSome_iff.mpr ?_
    simp only [reader_extReads, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl
    · exact ⟨_, mem_writers.mpr ⟨p + 1, h, rfl⟩, writer_lastWrite_zero b _⟩
    · exact ⟨_, mem_writers.mpr ⟨lastY b p, by omega, rfl⟩,
        writer_lastWrite_one_of (lastY_writes b p)⟩

/-- For `p < N`, the writers and the reader are a small input. -/
theorem small_writers_reader (h : p < N) :
    Small (writers b N ++ [reader (p + 1) (lastY b p)]) := by
  refine ⟨writerFirst_writers_reader h, fun a ha => ?_⟩
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨i, -, rfl⟩ := mem_writers.mp ha
    exact ⟨Nat.zero_lt_two, writer_size_le b i, fun o ho => (writer_ops ho).1⟩
  · rw [List.mem_singleton.mp ha]
    exact ⟨Nat.one_lt_two, Nat.le_refl 2, by simp [reader]⟩

/-- For `p < N`, the writers and the reader are at most `N + 2` transactions with values at most
`N`. -/
theorem bounded_writers_reader (h : p < N) :
    Bounded N (writers b N ++ [reader (p + 1) (lastY b p)]) := by
  refine ⟨by simp [length_writers], fun a ha o ho => ?_⟩
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨i, hi, rfl⟩ := mem_writers.mp ha
    exact (writer_ops ho).2.trans_le hi
  · have hle := lastY_le b p
    rw [List.mem_singleton.mp ha] at ho
    simp only [reader, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact h
    · exact Nat.le_trans hle h.le

/-- A prefix of a small input is small. -/
theorem Small.of_prefix (h : Small l₂) (hp : l₁ <+: l₂) : Small l₁ :=
  ⟨h.1.of_prefix hp, fun a ha => h.2 a (hp.subset ha)⟩

/-- A small input is clean. -/
theorem Small.clean (h : Small l₁) : Targets.Clean l₁ := h.1.clean

/-- A prefix of a bounded input is bounded. -/
theorem Bounded.of_prefix (h : Bounded N l₂) (hp : l₁ <+: l₂) : Bounded N l₁ :=
  ⟨Nat.le_trans hp.length_le h.1, fun a ha => h.2 a (hp.subset ha)⟩

/-- The writers are a small input. -/
theorem small_writers (b : ℕ → Bool) (N : ℕ) : Small (writers b N) := by
  refine ⟨writerFirst_writers b N, fun a ha => ?_⟩
  obtain ⟨i, -, rfl⟩ := mem_writers.mp ha
  exact ⟨Nat.zero_lt_two, writer_size_le b i, fun o ho => (writer_ops ho).1⟩

/-- The writers are a bounded input. -/
theorem bounded_writers (b : ℕ → Bool) (N : ℕ) : Bounded N (writers b N) := by
  refine ⟨by simp [length_writers], fun a ha o ho => ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_writers.mp ha
  exact (writer_ops ho).2.trans_le hi

/--
The input `writers b N` has at most `2 * (N + 1)` operations. The exact number is `N + 2` plus the
number of positions from 1 to `N` with the bit `true`.
-/
theorem ops_writers_le (b : ℕ → Bool) (N : ℕ) :
    (Params.ofTrace (writers b N)).ops ≤ 2 * (N + 1) := by
  change (ofTrace (writers b N)).numOps ≤ 2 * (N + 1)
  have h := List.sum_le_length_nsmul ((writers b N).map fun a => a.txn.size) 2 <| by
    refine List.forall_mem_map.mpr fun a ha => ?_
    obtain ⟨i, -, rfl⟩ := mem_writers.mp ha
    exact writer_size_le b i
  simpa [numOps_ofTrace, length_writers, Nat.mul_comm] using h

/-! ### The verdicts -/

/-- Let `p < N`. If the bit of `W_{p+1}` is `true`, then `W_{p+1}` writes key 1, and the history
with the reader violates each level. -/
theorem not_sat_of_bit (I : Level) (h : p < N) (hb : b (p + 1) = true) :
    ¬ ofTrace (writers b N ++ [reader (p + 1) (lastY b p)]) ⊨ I := by
  have hle := lastY_le b p
  have hsub : [(⟨0, writer b (lastY b p)⟩ : Arrival ℕ ℕ), ⟨0, writer b (p + 1)⟩].Sublist
      (writers b N ++ [reader (p + 1) (lastY b p)]) :=
    (pair_sublist_writers (by omega) h).trans (List.sublist_append_left _ _)
  exact not_sat_ofTrace_of_stale_read (r := reader (p + 1) (lastY b p)) (k := 1) (k' := 0)
    (writerFirst_writers_reader h).1 hsub rfl (by simp) (List.Sublist.refl _)
    (writer_lastWrite_one_of (lastY_writes b p)) (writer_lastWrite_zero b _)
    (Txn.writes_of_lastWrite (writer_lastWrite_one_of (Or.inr hb))) I

/--
Let `p < N`. If the bit of `W_{p+1}` is `false`, then `W_{p+1}` does not write key 1, and the
history with the reader satisfies each level. The serial order is `W_0, .., W_{p+1}`, the reader,
`W_{p+2}, .., W_N`.
-/
theorem sat_of_not_bit (I : Level) (h : p < N) (hb : b (p + 1) = false) :
    ofTrace (writers b N ++ [reader (p + 1) (lastY b p)]) ⊨ I := by
  have hI : I ≤ .ser := by cases I <;> decide
  refine Sat.mono hI ?_
  have hd := (writerFirst_writers_reader (b := b) h).1
  have hno := writers_noReads b N
  have hsid : ∀ a ∈ writers b N, a.sid ≠ 1 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := mem_writers.mp ha
    exact Nat.zero_ne_one
  obtain ⟨rest, hrest⟩ := writers_prefix (b := b) (Nat.succ_le_of_lt h)
  rw [← hrest] at hd hno hsid ⊢
  refine sat_ser_of_insert hd hno (fun a ha => hsid a (List.mem_append_right _ ha)) rfl ?_
  intro kv hkv
  simp only [reader_extReads, List.mem_cons, List.not_mem_nil, or_false] at hkv
  rcases hkv with rfl | rfl
  · exact applyAll_writers_zero b (p + 1)
  · refine (applyAll_writers_one b (p + 1)).trans ?_
    simp [lastY_succ, hb]

/--
**The verdict of the reader.** Let `p < N`. For each level, the history with the reader satisfies
the level if and only if the bit of `W_{p+1}` is `false`.
-/
theorem sat_writers_reader_iff (I : Level) (h : p < N) :
    ofTrace (writers b N ++ [reader (p + 1) (lastY b p)]) ⊨ I ↔ b (p + 1) = false := by
  refine ⟨fun hs => ?_, sat_of_not_bit I h⟩
  by_contra hb
  exact not_sat_of_bit I h (Bool.not_eq_false _ ▸ hb) hs

end IsolationMonitoring.TwoKeys
