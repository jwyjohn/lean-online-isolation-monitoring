module

public import IsolationMonitoring.Monitoring.Optimal.LowerBound

/-!
# A second read of each key that a transaction reads but does not write

`expand` puts a transaction without writes after each arrival in the same session.
It repeats the external reads of keys that the arrival does not write.
The second transaction can still read these versions at the same staleness limit.

The expansion commutes with concatenation and preserves each list of versions.
`updateStale_expand` and `within_expand` preserve the input conditions and name limits.
`first` and `second` give the two identifiers for each original transaction.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open Admissible History Staleness

/-- Repeat the external reads on keys that the transaction does not write. -/
def repeatReads (t : Txn ℕ ℕ) : Txn ℕ ℕ :=
  ⟨(t.extReads.filter fun x => !decide (t.Writes x.1)).map fun x => .read x.1 x.2⟩

/-- Insert a second transaction in the same session after each arrival. -/
def expand (l : List (Arrival ℕ ℕ)) : List (Arrival ℕ ℕ) :=
  l.flatMap fun a => [a, ⟨a.sid, repeatReads a.txn⟩]

variable {d K V S k v : ℕ} {l : List (Arrival ℕ ℕ)} {t : Txn ℕ ℕ} {a : Arrival ℕ ℕ}

theorem repeat_spec (t : Txn ℕ ℕ) :
    (repeatReads t).writeKeys = [] ∧ (repeatReads t).IntConsistent ∧
    (repeatReads t).extReads = t.extReads.filter fun x => !decide (t.Writes x.1) := by
  simpa [repeatReads] using Txn.reads_spec
    (t.extReads.filter fun x => !decide (t.Writes x.1)) Prod.fst Prod.snd

theorem repeat_mem {x : ℕ × ℕ} :
    x ∈ (repeatReads t).extReads ↔ x ∈ t.extReads ∧ ¬ t.Writes x.1 := by
  simp [(repeat_spec t).2.2]

theorem repeat_no_write (t : Txn ℕ ℕ) (k : ℕ) : ¬ (repeatReads t).Writes k := by
  simp [Txn.Writes, (repeat_spec t).1]

/-- An expanded continuation is independent of the prefix. -/
theorem expand_append (l r : List (Arrival ℕ ℕ)) : expand (l ++ r) = expand l ++ expand r :=
  List.flatMap_append

theorem expand_concat (l : List (Arrival ℕ ℕ)) (a : Arrival ℕ ℕ) :
    expand (l ++ [a]) = expand l ++ [a] ++ [⟨a.sid, repeatReads a.txn⟩] := by
  rw [expand_append, List.append_assoc]
  rfl

/-- The extra transactions leave all version lists unchanged. -/
theorem versions_expand (l : List (Arrival ℕ ℕ)) (k : ℕ) :
    versions (expand l) k = versions l k := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [expand_concat, versions_concat, versions_concat, versions_concat, ih]
    simp [Txn.lastWrite_eq_none.mpr (repeat_no_write _ _)]

private theorem original (ha : a ∈ expand l) (hw : a.txn.Writes k) : a ∈ l := by
  obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp ha
  rcases List.mem_cons.mp h with rfl | h
  · exact hb
  obtain rfl := List.mem_singleton.mp h
  exact (repeat_no_write _ _ hw).elim

private theorem keep (h : updateStale d (l ++ [a])) (ih : updateStale d (expand l)) :
    updateStale d (expand l ++ [a]) := by
  have hf : Fresh d (expand l ++ [a]) := fresh_concat.mpr ⟨ih.2, fun x hx => by
    rw [versions_expand]
    exact (fresh_concat.mp h.2).2 x hx⟩
  obtain ⟨_, hw, ha⟩ := noBlindOverwrite_concat_iff.mp h.1
  refine ⟨noBlindOverwrite_concat_iff.mpr ⟨ih.1, hf.writerFirst ?_ ?_, ?_⟩, hf⟩
  · refine differentiated_ofTrace_concat_iff.mpr ⟨ih.1.1.1, fun b hb k v he => ?_⟩
    exact (differentiated_ofTrace_concat_iff.mp hw.1).2 b
      (original hb (Txn.writes_of_lastWrite he)) k v he
  · exact intConsistent_ofTrace_concat_iff.mpr
      ⟨ih.1.1.2.1, (intConsistent_ofTrace_concat_iff.mp hw.2.1).2⟩
  · intro k hk
    exact (ha k hk).imp_right fun hn b hb he => hn b (original hb he) he

private theorem repeat_step (h : updateStale d (l ++ [a])) :
    updateStale d (l ++ [a] ++ [⟨a.sid, repeatReads a.txn⟩]) := by
  have hf : Fresh d (l ++ [a] ++ [⟨a.sid, repeatReads a.txn⟩]) := by
    refine fresh_concat.mpr ⟨h.2, fun x hx => ?_⟩
    obtain ⟨hr, hn⟩ := repeat_mem.mp hx
    rw [versions_concat, Txn.lastWrite_eq_none.mpr hn]
    exact (fresh_concat.mp h.2).2 x hr
  refine ⟨noBlindOverwrite_concat_iff.mpr ⟨h.1, hf.writerFirst ?_ ?_, ?_⟩, hf⟩
  · exact differentiated_concat_of_not_writes h.1.1.1 (repeat_no_write _)
  · exact intConsistent_ofTrace_concat_iff.mpr ⟨h.1.1.2.1, (repeat_spec _).2.1⟩
  · exact fun k hk => (repeat_no_write _ k hk).elim

/-- Repeating the reads preserves membership in `updateStale d`. -/
theorem updateStale_expand (hl : updateStale d l) : updateStale d (expand l) := by
  induction l using List.reverseRecOn with
  | nil => exact hl
  | append_singleton l a ih =>
    rw [expand_concat]
    exact repeat_step (keep hl (ih (hl.of_prefix (List.prefix_append _ _))))

/-- The expansion preserves membership in `SI.Within d K V S` with the same limits. -/
theorem within_expand (hl : SI.Within d K V S l) : SI.Within d K V S (expand l) := by
  refine ⟨updateStale_expand hl.1, ?_⟩
  intro b hb
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp hb
  rcases List.mem_cons.mp h with rfl | h
  · exact hl.2 _ ha
  obtain rfl := List.mem_singleton.mp h
  refine ⟨(hl.2 a ha).1, fun o ho => ?_⟩
  obtain ⟨⟨k,v⟩, hx, rfl⟩ := List.mem_map.mp ho
  exact hl.2.of_mem_extReads ha (List.mem_filter.mp hx).1

/-- The original transaction at its new index. -/
def first (x : TxnId) : TxnId := ⟨x.sid, 2 * x.idx⟩

/-- The transaction that repeats the reads. -/
def second (x : TxnId) : TxnId := ⟨x.sid, 2 * x.idx + 1⟩

/-- The original identifier for either member of the pair. -/
def base (x : TxnId) : TxnId := ⟨x.sid, x.idx / 2⟩

@[simp] theorem base_first (x : TxnId) : base (first x) = x := by
  simp [base, first]

@[simp] theorem base_second (x : TxnId) : base (second x) = x := by
  have he : (2*x.idx+1)/2 = x.idx := by omega
  simp [base, second, he]

theorem cases_pair (x : TxnId) : x = first (base x) ∨ x = second (base x) := by
  obtain ⟨s,i⟩ := x
  simp [first, second, base]
  omega

private theorem session_expand (l : List (Arrival ℕ ℕ)) (s : ℕ) :
    (ofTrace (expand l)).session s =
      ((ofTrace l).session s).flatMap fun t => [t, repeatReads t] := by
  simp only [session_ofTrace]
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ((a :: ⟨a.sid, repeatReads a.txn⟩ :: expand l).filter _).map _ = _
    by_cases h : a.sid = s <;> simp [h, ih]

theorem length_expand (l : List (Arrival ℕ ℕ)) (s : ℕ) :
    ((ofTrace (expand l)).session s).length = 2 * ((ofTrace l).session s).length := by
  rw [session_expand]
  induction (ofTrace l).session s with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
    omega

theorem mem_first {x : TxnId} : first x ∈ ofTrace (expand l) ↔ x ∈ ofTrace l := by
  simp [mem_def, first, length_expand]

theorem mem_second {x : TxnId} : second x ∈ ofTrace (expand l) ↔ x ∈ ofTrace l := by
  simp only [mem_def, second, length_expand]
  omega

theorem mem_base {x : TxnId} (hx : x ∈ ofTrace (expand l)) : base x ∈ ofTrace l := by
  simp only [mem_def, base, length_expand] at hx ⊢
  omega

private theorem get_pair (ts : List (Txn ℕ ℕ)) (i : ℕ) :
    let us := ts.flatMap fun t => [t, repeatReads t]
    us.getD (2*i) Txn.nil = ts.getD i Txn.nil ∧
    us.getD (2*i+1) Txn.nil = repeatReads (ts.getD i Txn.nil) := by
  induction ts generalizing i with
  | nil => exact ⟨rfl, rfl⟩
  | cons t ts ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i =>
      rw [Nat.mul_succ]
      exact ih i

theorem txn_first (l : List (Arrival ℕ ℕ)) (x : TxnId) :
    (ofTrace (expand l)).txn (first x) = (ofTrace l).txn x := by
  rw [txn, session_expand]
  exact (get_pair _ _).1

theorem txn_second (l : List (Arrival ℕ ℕ)) (x : TxnId) :
    (ofTrace (expand l)).txn (second x) = repeatReads ((ofTrace l).txn x) := by
  rw [txn, session_expand]
  exact (get_pair _ _).2

end IsolationMonitoring.Optimal.SER.Window
