module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountColumns

/-!
# A family of updates for paths between SI writers

Use two groups of `m` keys. Give each key its own writer session. In round zero
initialize the keys. In each later round, update all keys in order. Each writer
in the second group reads a subset of the first group at the current round.
Each update transaction also reads the preceding version of its own key.

`within_rounds` gives the bounds and the input conditions. The session of a key
has one transaction per round. Its position is the round number.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Optimal

variable {d m K V S n j k r u v : ℕ}

/-- One Boolean choice per round after initialization and ordered pair across the groups. -/
abbrev Choices (d m : ℕ) := Fin (d - 1) → Fin m → Fin m → Bool

/-- The writer of `k` in round `r` reads the current version of `u` in the first group. -/
def selected (F : Choices d m) (k r u : ℕ) : Bool :=
  if h : 0 < r ∧ r < d ∧ m ≤ k ∧ k < 2 * m ∧ u < m then
    F ⟨r - 1, by omega⟩ ⟨u, h.2.2.2.2⟩ ⟨k - m, by omega⟩
  else false

variable {F : Choices d m}

/-- A selection uses a positive round below `d`, a target in the second group
and a source in the first group. -/
theorem selected_bounds (h : selected F k r u = true) :
    0 < r ∧ r < d ∧ m ≤ k ∧ k < 2 * m ∧ u < m := by
  unfold selected at h
  split at h <;> first | assumption | contradiction

/-- In round `t + 1`, the selection from key `i` to key `m + j` is the bit `F t i j`. -/
theorem selected_bit (F : Choices d m) (t : Fin (d - 1)) (i j : Fin m) :
    selected F (m + j.val) (t.val + 1) i.val = F t i j := by
  unfold selected
  split
  · simp
  · omega

/-- The own parent and the selected versions of the first group. -/
def roundReads (F : Choices d m) (k r : ℕ) : List (ℕ × ℕ) :=
  (if r = 0 then [] else [(k, r - 1)]) ++
    ((List.range m).filter (selected F k r)).map fun u => (u, r)

/-- Read the specified versions, then write the round number to the key. -/
def roundTxn (F : Choices d m) (k r : ℕ) : Txn ℕ ℕ :=
  ⟨((roundReads F k r).map fun p => .read p.1 p.2) ++ [.write k r]⟩

/-- The transaction for key `k` writes exactly that key. -/
theorem round_writes : (roundTxn F k r).Writes u ↔ u = k := by
  unfold Txn.Writes
  rw [roundTxn, (Txn.read_write_spec (roundReads F k r) k r).1]
  exact List.mem_singleton

/-- The last write on the key gives the round number. -/
theorem round_last : (roundTxn F k r).lastWrite k = some r :=
  (Txn.read_write_spec (roundReads F k r) k r).2.1

/-- The external reads are the preceding version of the key, if any, and the
versions of the selected keys in this round. -/
theorem round_reads : (u, v) ∈ (roundTxn F k r).extReads ↔
    (u = k ∧ r = v + 1) ∨ (selected F k r u = true ∧ v = r) := by
  have he : (roundTxn F k r).extReads = roundReads F k r :=
    (Txn.read_write_spec (roundReads F k r) k r).2.2.2
  have hm : selected F k r u = true → u < m := fun h => (selected_bounds h).2.2.2.2
  rw [he, roundReads, List.mem_append]
  apply or_congr
  · split <;> simp <;> omega
  · simp only [List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq]
    exact ⟨fun ⟨_, ⟨_, hs⟩, e, h⟩ => ⟨e ▸ hs, h.symm⟩,
      fun ⟨hs, h⟩ => ⟨u, ⟨hm hs, hs⟩, rfl, h.symm⟩⟩

/-- The first `j` writes in round `r`, each in the session of its key. -/
def roundBlock (F : Choices d m) (r j : ℕ) : List (Arrival ℕ ℕ) :=
  (List.range j).map fun k => ⟨k, roundTxn F k r⟩

/-- The first `n` full rounds. The input for the bound has `d` rounds. -/
def rounds (F : Choices d m) (n : ℕ) : List (Arrival ℕ ℕ) :=
  (List.range n).flatMap fun r => roundBlock F r (2 * m)

/-- One more round appends the block for all `2 * m` keys. -/
theorem rounds_succ (F : Choices d m) (n : ℕ) :
    rounds F (n+1) = rounds F n ++ roundBlock F n (2*m) := by
  simp [rounds, List.range_succ]

private theorem block_succ (F : Choices d m) (n j : ℕ) :
    roundBlock F n (j+1) = roundBlock F n j ++ [⟨j, roundTxn F j n⟩] := by
  simp [roundBlock, List.range_succ]

/-- The arrivals are exactly the transactions for rounds below `n` and keys below
`2 * m`. Each key uses its own session. -/
theorem mem_rounds {a : Arrival ℕ ℕ} : a ∈ rounds F n ↔
    ∃ r < n, ∃ k < 2 * m, (⟨k, roundTxn F k r⟩ : Arrival ℕ ℕ) = a := by
  simp [rounds, roundBlock]

private theorem mem_before {a : Arrival ℕ ℕ} (ha : a ∈ rounds F n ++ roundBlock F n j) :
    ∃ k r, (r < n ∨ (r = n ∧ k < j)) ∧ (⟨k, roundTxn F k r⟩ : Arrival ℕ ℕ) = a := by
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨r, hr, k, _, he⟩ := mem_rounds.mp h
    exact ⟨k, r, Or.inl hr, he⟩
  · obtain ⟨k, hk, he⟩ := List.mem_map.mp h
    exact ⟨k, n, Or.inr ⟨rfl, List.mem_range.mp hk⟩, he⟩

private theorem noBlind_step (h : Admissible.noBlindOverwrite (rounds F n ++ roundBlock F n j))
    (hj : j < 2*m) :
    Admissible.noBlindOverwrite (rounds F n ++ roundBlock F n (j+1)) := by
  rw [block_succ, ← List.append_assoc, Admissible.noBlindOverwrite_concat_iff]
  refine ⟨h, Admissible.writerFirst_concat_iff.mpr ⟨h.1, ?_,
    (Txn.read_write_spec (roundReads F j n) j n).2.2.1, ?_⟩, ?_⟩
  · refine differentiated_ofTrace_concat_iff.mpr ⟨h.1.1, ?_⟩
    intro b hb k v hw ht
    obtain ⟨u, r, hr, rfl⟩ := mem_before hb
    obtain rfl : k = j := round_writes.mp (Txn.writes_of_lastWrite ht)
    obtain rfl : k = u := round_writes.mp (Txn.writes_of_lastWrite hw)
    have h₁ := Option.some.inj (round_last.symm.trans hw)
    have h₂ := Option.some.inj (round_last.symm.trans ht)
    omega
  · rintro ⟨u,v⟩ he
    refine writer?_ofTrace_isSome_iff.mpr ⟨⟨u, roundTxn F u v⟩, ?_, round_last⟩
    rcases round_reads.mp he with ⟨rfl, h⟩ | ⟨hs, rfl⟩
    · exact List.mem_append_left _ (mem_rounds.mpr ⟨v, by omega, u, hj, rfl⟩)
    · obtain ⟨_, _, _, _, _⟩ := selected_bounds hs
      exact List.mem_append_right _ (List.mem_map.mpr ⟨u, List.mem_range.mpr (by omega), rfl⟩)
  · intro k hk
    obtain rfl : k = j := round_writes.mp hk
    by_cases hn : n = 0
    · right
      intro b hb hw
      obtain ⟨u, r, hr, rfl⟩ := mem_before hb
      have he : k = u := round_writes.mp hw
      omega
    · exact .inl (List.mem_map.mpr
        ⟨(k,n-1), round_reads.mpr (.inl ⟨rfl, by omega⟩), rfl⟩)

/-- Every choice of reads and number of rounds gives an input without blind overwrites. -/
theorem noBlind_rounds (F : Choices d m) (n : ℕ) : Admissible.noBlindOverwrite (rounds F n) := by
  induction n with
  | zero => exact Admissible.noBlindOverwrite_nil
  | succ n ih =>
    have aux (j : ℕ) (hj : j ≤ 2*m) :
        Admissible.noBlindOverwrite (rounds F n ++ roundBlock F n j) := by
      induction j with
      | zero => simpa [roundBlock] using ih
      | succ j ih => exact noBlind_step (ih (by omega)) hj
    rw [rounds_succ]
    exact aux _ le_rfl

/-- In `d` rounds, sessions and keys are below `2 * m`, and values are below `d`. -/
theorem names_rounds (F : Choices d m) : NamesBelow (2*m) (2*m) d (rounds F d) := by
  intro a ha
  obtain ⟨r, hr, k, hk, rfl⟩ := mem_rounds.mp ha
  refine ⟨hk, ?_⟩
  intro o ho
  rcases List.mem_append.mp ho with h | h
  · obtain ⟨⟨u,v⟩, he, rfl⟩ := List.mem_map.mp h
    change u < 2*m ∧ v < d
    have he' : (u,v) ∈ (roundTxn F k r).extReads := by
      rwa [roundTxn, (Txn.read_write_spec (roundReads F k r) k r).2.2.2]
    rcases round_reads.mp he' with h | ⟨hs, _⟩
    · omega
    · have := selected_bounds hs
      omega
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨hk, hr⟩

/-- Each input uses at most `2 * m` keys, at most `2 * m` sessions and at most `d` values.
For `2 * m ≤ K`, `2 * m ≤ S` and `d ≤ V`, it belongs to `SI.Within d K V S`. -/
theorem within_rounds (F : Choices d m) (hk : 2*m ≤ K) (hs : 2*m ≤ S) (hv : d ≤ V) :
    SI.Within d K V S (rounds F d) := by
  have h := noBlind_rounds F d
  have hn := names_rounds F
  refine ⟨⟨h, ?_⟩, hn.mono hs hk hv⟩
  intro p a hp kv hkv
  have hpl := (List.prefix_append p [a]).trans hp
  have hlen := length_versions_le (h.of_prefix hpl).1.1 (hn.of_prefix hpl) kv.1
  rw [List.take_of_length_le hlen]
  exact mem_versions.mpr (writer?_ofTrace_isSome_iff.mp (h.1.2.2 p a hp kv hkv))

private theorem block_filter (F : Choices d m) (n j k : ℕ) :
    ((roundBlock F n j).filter fun a => a.sid = k).map Arrival.txn =
      if k < j then [roundTxn F k n] else [] := by
  induction j with
  | zero => simp [roundBlock]
  | succ j ih =>
    rw [block_succ, List.filter_append, List.map_append, ih]
    rcases lt_trichotomy k j with h | rfl | h
    · simp [h, h.trans (Nat.lt_succ_self _), h.ne']
    · simp
    · simp [h.ne, h.le, Nat.not_lt.mpr h]

/-- Each session below `2 * m` has one transaction per round in round order.
All other sessions are empty. -/
theorem rounds_session (F : Choices d m) (n k : ℕ) :
    (ofTrace (rounds F n)).session k =
      if k < 2*m then (List.range n).map (roundTxn F k) else [] := by
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    rw [rounds_succ, session_ofTrace, List.filter_append, List.map_append,
      ← session_ofTrace, ih, block_filter, List.range_succ, List.map_append]
    split <;> simp

/-- A transaction belongs to the history exactly when its session is below `2 * m`
and its position is below the number of rounds. -/
theorem rounds_mem {t : TxnId} :
    t ∈ ofTrace (rounds F n) ↔ t.sid < 2*m ∧ t.idx < n := by
  rw [mem_def, rounds_session]
  split <;> simp_all

/-- The session and position of a transaction give its key and round. -/
theorem rounds_txn {t : TxnId} (h : t ∈ ofTrace (rounds F n)) :
    (ofTrace (rounds F n)).txn t = roundTxn F t.sid t.idx := by
  obtain ⟨hk, hn⟩ := rounds_mem.mp h
  simp [txn, rounds_session, hk, List.getD_eq_getElem?_getD, hn]

variable {x y : TxnId}

/-- In the round family, `x` writes version `(k, v)` exactly when it occurs
in the history with session index `k` and transaction index `v`. -/
theorem rounds_writer :
    (ofTrace (rounds F d)).writer? k v = some x ↔
      x ∈ ofTrace (rounds F d) ∧ k = x.sid ∧ v = x.idx := by
  rw [writer?_eq_some_iff (noBlind_rounds F d).1.1]
  refine and_congr_right fun hx => ?_
  rw [rounds_txn hx]
  constructor
  · intro hw
    have hk := round_writes.mp (Txn.writes_of_lastWrite hw)
    rw [hk] at hw
    exact ⟨hk, Option.some.inj (hw.symm.trans round_last)⟩
  · rintro ⟨rfl,rfl⟩
    exact round_last

/-- A read from `x` uses the key with index `x.sid`. The reader is the next
transaction in that session or selects this key in the same round. -/
theorem rounds_wr (h : (ofTrace (rounds F d)).toAbs.wrK k x y) :
    k = x.sid ∧ ((x.sid = y.sid ∧ y.idx = x.idx + 1) ∨
      (selected F y.sid y.idx x.sid = true ∧ x.idx = y.idx)) := by
  have hy : y ∈ ofTrace (rounds F d) := (mem_of_rel (Or.inr h.wr)).2
  obtain ⟨v, hv, hw⟩ := mem_toAbs_reads.mp h
  obtain ⟨_, hk, he⟩ := rounds_writer.mp hw
  rw [rounds_txn hy, hk, he] at hv
  exact ⟨hk, round_reads.mp hv⟩

/-- A child on key `k` belongs to session `k` and writes in the next round. -/
theorem rounds_child (h : (ofTrace (rounds F d)).toAbs.Child k x y) :
    k = y.sid ∧ y.idx = x.idx + 1 := by
  have hw := h.writes
  rw [toAbs_writes_iff, rounds_txn (mem_of_toAbs_writes h.writes)] at hw
  have hk := round_writes.mp hw
  obtain ⟨he, ⟨_, hr⟩ | ⟨hs, _⟩⟩ := rounds_wr h.wrK
  · exact ⟨hk, hr⟩
  · have := selected_bounds hs
    omega

end IsolationMonitoring.SI.Front
