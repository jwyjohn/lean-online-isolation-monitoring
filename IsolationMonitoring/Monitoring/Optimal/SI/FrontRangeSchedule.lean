module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountColumns

/-!
# Schedules for lower bounds with few sessions

Each session has one transaction per round. A schedule assigns a writer to each
version and specifies additional reads. A transaction reads the parents of its
writes and the additional versions before its writes. The value of a version is
its number on its key, starting at zero. A valid schedule assigns at most
`d` versions to each key.

`Schedule.Valid.within` gives the name limits, the staleness limit and the absence of
blind overwrites. The round and session of each writer give its transaction identifier.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Optimal Staleness

/-- The number of versions per key, the writer of each version and the extra reads. -/
structure Schedule (d K S n : ℕ) where
  /-- Number of versions of a key. -/
  count : ℕ → ℕ
  /-- Writer of the version with the given key and value. -/
  pos : ℕ → ℕ → TxnId
  /-- An additional read of the version in this transaction. -/
  extra : TxnId → ℕ → ℕ → Bool

namespace Schedule

variable {d K S n k v i s : ℕ} {t u : TxnId} {F : Schedule d K S n}

/-- The transaction of the earlier round comes first. In a round, use session order
by number. -/
def Precedes (t u : TxnId) : Prop :=
  t.idx < u.idx ∨ (t.idx = u.idx ∧ t.sid < u.sid)

/-- Each writer has a position. Successive versions of a key use the same session
in increasing rounds. Each extra read follows its writer and occurs in a round
before the next writer of the key, if any. -/
structure Valid (F : Schedule d K S n) : Prop where
  /-- All versions of a key fit in its window. -/
  limit : ∀ {k}, k < K → F.count k ≤ d
  /-- The writer is in the schedule. -/
  bounds : ∀ {k v}, k < K → v < F.count k →
    (F.pos k v).sid < S ∧ (F.pos k v).idx < n
  /-- Version order agrees with session order. -/
  order : ∀ {k v w}, k < K → v < w → w < F.count k →
    (F.pos k v).sid = (F.pos k w).sid ∧ (F.pos k v).idx < (F.pos k w).idx
  /-- An extra read follows its writer and precedes the round of any successor. -/
  reads : ∀ {t k v}, k < K → v < F.count k → F.extra t k v = true →
    Precedes (F.pos k v) t ∧ (v+1 < F.count k → t.idx < (F.pos k (v+1)).idx)

/-- The pairs of keys and values from which the schedule selects operations. -/
def pairs (F : Schedule d K S n) : List (ℕ × ℕ) :=
  ((List.range K) ×ˢ (List.range d)).filter fun p => p.2 < F.count p.1

/-- The external reads of the transaction. -/
def reads (F : Schedule d K S n) (t : TxnId) : List (ℕ × ℕ) :=
  F.pairs.filter fun p => decide (p.2+1 < F.count p.1 ∧ F.pos p.1 (p.2+1) = t) ||
    F.extra t p.1 p.2

/-- The writes of the transaction. -/
def writes (F : Schedule d K S n) (t : TxnId) : List (ℕ × ℕ) :=
  F.pairs.filter fun p => F.pos p.1 p.2 = t

/-- The transaction reads all selected versions before its writes. -/
def transaction (F : Schedule d K S n) (t : TxnId) : Txn ℕ ℕ :=
  ⟨((F.reads t).map fun p => .read p.1 p.2) ++ (F.writes t).map fun p => .write p.1 p.2⟩

private theorem spec (r w : List (ℕ × ℕ)) :
    let a : Txn ℕ ℕ := ⟨(r.map fun p => .read p.1 p.2) ++ w.map fun p => .write p.1 p.2⟩
    a.IntConsistent ∧ a.extReads = r ∧
      ∀ k, a.lastWrite k = Txn.bufAux (fun _ => none) (w.map fun p => .write p.1 p.2) k := by
  simp only [Txn.IntConsistent, Txn.extReads, Txn.lastWrite]
  induction r with
  | cons p r ih => exact ⟨ih.1, congrArg (p :: ·) ih.2.1, ih.2.2⟩
  | nil =>
    have hw (f : ℕ → Option ℕ) :
        Txn.intConsAux f (w.map fun p => .write p.1 p.2) = true ∧
        Txn.extReadsAux f (w.map fun p => .write p.1 p.2) = [] := by
      induction w generalizing f with
      | nil => exact ⟨rfl,rfl⟩
      | cons p w ih => exact ih _
    exact ⟨(hw _).1, (hw _).2, fun _ => rfl⟩

private theorem buf_mem (w : List (ℕ × ℕ)) (f : ℕ → Option ℕ)
    (h : Txn.bufAux f (w.map fun p => .write p.1 p.2) k = some v) :
    f k = some v ∨ (k,v) ∈ w := by
  induction w generalizing f with
  | nil => exact Or.inl h
  | cons p w ih =>
    rcases ih (Function.update f p.1 (some p.2)) h with hv | hm
    · by_cases hk : k = p.1
      · simp [hk] at hv
        exact Or.inr (List.mem_cons.mpr (Or.inl (Prod.ext hk hv.symm)))
      · exact Or.inl (by simpa [hk] using hv)
    · exact Or.inr (List.mem_cons_of_mem _ hm)

/-- Each transaction writes at most one version per key. -/
theorem Valid.pos_inj (h : F.Valid) (hk : k < K) {w : ℕ} (hv : v < F.count k)
    (hw : w < F.count k) (he : F.pos k v = F.pos k w) : v = w := by
  rcases lt_trichotomy v w with a | a | a
  · exact ((h.order hk a hw).2.ne (congrArg TxnId.idx he)).elim
  · exact a
  · exact ((h.order hk a hv).2.ne (congrArg TxnId.idx he.symm)).elim

private theorem Valid.mem_pairs (h : F.Valid) :
    (k,v) ∈ F.pairs ↔ k < K ∧ v < F.count k := by
  simp only [pairs, List.mem_filter, List.mem_product, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩, fun ⟨a,b⟩ => ⟨⟨a,b.trans_le (h.limit a)⟩,b⟩⟩

/-- Each external read is either the parent of a write or an extra read. -/
theorem Valid.ext (h : F.Valid) :
    (k,v) ∈ (F.transaction t).extReads ↔ k < K ∧ v < F.count k ∧
      ((v+1 < F.count k ∧ F.pos k (v+1) = t) ∨ F.extra t k v = true) := by
  rw [transaction, (spec (F.reads t) (F.writes t)).2.1]
  simp only [Schedule.reads, List.mem_filter, h.mem_pairs, Bool.or_eq_true, decide_eq_true_eq,
    and_assoc]

/-- The last write of the key is exactly its assigned version. -/
theorem Valid.last (h : F.Valid) :
    (F.transaction t).lastWrite k = some v ↔ k < K ∧ v < F.count k ∧ F.pos k v = t := by
  have imp {w : ℕ} (he : (F.transaction t).lastWrite k = some w) :
      k < K ∧ w < F.count k ∧ F.pos k w = t := by
    rw [transaction, (spec (F.reads t) (F.writes t)).2.2] at he
    have hm := (buf_mem (F.writes t) _ he).resolve_left (by simp)
    simpa only [writes, List.mem_filter, h.mem_pairs, decide_eq_true_eq, and_assoc] using hm
  refine ⟨imp, ?_⟩
  rintro ⟨hk,hv,hp⟩
  have hw : (F.transaction t).Writes k := by
    have hm : (k,v) ∈ F.writes t :=
      List.mem_filter.mpr ⟨h.mem_pairs.mpr ⟨hk,hv⟩, decide_eq_true hp⟩
    exact List.mem_filterMap.mpr ⟨.write k v,
      List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩), rfl⟩
  obtain ⟨w,he⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hw)
  obtain ⟨_,hw,ht⟩ := imp he
  rwa [h.pos_inj hk hv hw (hp.trans ht.symm)]

/-- The arrival in a cell of the schedule. -/
def arrival (F : Schedule d K S n) (t : TxnId) : Arrival ℕ ℕ := ⟨t.sid,F.transaction t⟩

/-- The arrivals of the first `s` sessions in round `i`. -/
def block (F : Schedule d K S n) (i s : ℕ) : List (Arrival ℕ ℕ) :=
  (List.range s).map fun j => F.arrival ⟨j,i⟩

/-- All arrivals of the first `i` rounds. -/
def start (F : Schedule d K S n) (i : ℕ) : List (Arrival ℕ ℕ) :=
  (List.range i).flatMap fun r => F.block r S

/-- The full input of the schedule. -/
def trace (F : Schedule d K S n) := F.start n

private theorem block_succ : F.block i (s+1) = F.block i s ++ [F.arrival ⟨s,i⟩] := by
  simp [block, List.range_succ]

private theorem start_succ : F.start (i+1) = F.start i ++ F.block i S := by
  simp [start, List.range_succ]

private theorem mem_before {b : Arrival ℕ ℕ} (hb : b ∈ F.start i ++ F.block i s) :
    ∃ t, Precedes t ⟨s,i⟩ ∧ F.arrival t = b := by
  simp only [start,block,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_map] at hb
  rcases hb with ⟨j,hj,r,_,he⟩ | ⟨r,hr,he⟩
  · exact ⟨⟨r,j⟩, Or.inl hj, he⟩
  · exact ⟨⟨r,i⟩, Or.inr ⟨rfl,hr⟩, he⟩

private theorem Valid.step (h : F.Valid)
    (ha : Admissible.noBlindOverwrite (F.start i ++ F.block i s)) :
    Admissible.noBlindOverwrite (F.start i ++ F.block i (s+1)) := by
  rw [block_succ, ← List.append_assoc, Admissible.noBlindOverwrite_concat_iff]
  let t : TxnId := ⟨s,i⟩
  refine ⟨ha, Admissible.writerFirst_concat_iff.mpr
    ⟨ha.1, ?_, (spec (F.reads t) (F.writes t)).1, ?_⟩, ?_⟩
  · refine differentiated_ofTrace_concat_iff.mpr ⟨ha.1.1, ?_⟩
    intro b hb k v hw ht
    obtain ⟨u,hu,rfl⟩ := mem_before hb
    have he := (h.last.mp hw).2.2.symm.trans (h.last.mp ht).2.2
    rw [he] at hu
    simp [Precedes] at hu
  · rintro ⟨k,v⟩ he
    obtain ⟨hk,hv,hr⟩ := h.ext.mp he
    have hp : Precedes (F.pos k v) t := by
      rcases hr with ⟨hw,hp⟩ | ex
      · have := (h.order hk (Nat.lt_succ_self _) hw).2
        rw [hp] at this
        exact Or.inl this
      · exact (h.reads hk hv ex).1
    refine writer?_ofTrace_isSome_iff.mpr ⟨F.arrival (F.pos k v), ?_,
      h.last.mpr ⟨hk,hv,rfl⟩⟩
    rcases hp with a | ⟨a,b⟩
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr a,
        List.mem_map.mpr ⟨_, List.mem_range.mpr (h.bounds hk hv).1, rfl⟩⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_range.mpr b,
        congrArg F.arrival (congrArg₂ TxnId.mk rfl a.symm)⟩)
  · intro k hw
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hw)
    obtain ⟨hk,hv,hp⟩ := h.last.mp hv
    cases v with
    | succ v =>
      exact Or.inl (List.mem_map.mpr ⟨(k,v),h.ext.mpr
        ⟨hk, by omega, Or.inl ⟨hv,hp⟩⟩,rfl⟩)
    | zero =>
      right
      intro b hb hw
      obtain ⟨u,hu,rfl⟩ := mem_before hb
      obtain ⟨w,he⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hw)
      obtain ⟨_,hw,he⟩ := h.last.mp he
      rw [← he, ← hp] at hu
      cases w with
      | zero => simp [Precedes] at hu
      | succ w =>
        have := (h.order hk (Nat.zero_lt_succ _) hw).2
        exact this.not_ge (hu.elim Nat.le_of_lt fun a => a.1.le)

/-- All reads resolve and every overwrite has an external read of the key. -/
theorem Valid.noBlind (h : F.Valid) : Admissible.noBlindOverwrite F.trace := by
  have aux (i : ℕ) : Admissible.noBlindOverwrite (F.start i) := by
    induction i with
    | zero => exact Admissible.noBlindOverwrite_nil
    | succ i ih =>
      have next (s : ℕ) : Admissible.noBlindOverwrite (F.start i ++ F.block i s) := by
        induction s with
        | zero => simpa [block] using ih
        | succ s ih => exact h.step ih
      rw [start_succ]
      exact next S
  exact aux n

/-- All sessions, keys and values satisfy the schedule limits. -/
theorem names (F : Schedule d K S n) : NamesBelow S K d F.trace := by
  intro a ha
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hi
  refine ⟨List.mem_range.mp hs, ?_⟩
  intro op ho
  rcases List.mem_append.mp ho with he | he <;>
    obtain ⟨⟨k,v⟩,hp,rfl⟩ := List.mem_map.mp he <;>
    change k < K ∧ v < d <;>
    exact (by simpa only [List.mem_product,List.mem_range] using
      (List.mem_filter.mp (List.mem_filter.mp hp).1).1)

/-- Each valid schedule is in the full input class for its bounds. -/
theorem Valid.within (h : F.Valid) : SI.Within d K d S F.trace := by
  refine ⟨⟨h.noBlind, ?_⟩, F.names⟩
  intro p a hp kv hkv
  have hpl := (List.prefix_append p [a]).trans hp
  have hlen := length_versions_le (h.noBlind.of_prefix hpl).1.1 (F.names.of_prefix hpl) kv.1
  rw [List.take_of_length_le hlen]
  exact mem_versions.mpr (writer?_ofTrace_isSome_iff.mp (h.noBlind.1.2.2 p a hp kv hkv))

private theorem block_filter (F : Schedule d K S n) (i j s : ℕ) :
    ((F.block i j).filter fun a => a.sid = s).map Arrival.txn =
      if s < j then [F.transaction ⟨s,i⟩] else [] := by
  induction j with
  | zero => simp [block]
  | succ j ih =>
    rw [block_succ, List.filter_append, List.map_append, ih]
    rcases lt_trichotomy s j with h | rfl | h
    · simp [arrival,h,h.trans (Nat.lt_succ_self _), h.ne']
    · simp [arrival]
    · simp [arrival,h.ne,h.le,Nat.not_lt.mpr h]

private theorem session (F : Schedule d K S n) (i s : ℕ) :
    (ofTrace (F.start i)).session s =
      if s < S then (List.range i).map fun j => F.transaction ⟨s,j⟩ else [] := by
  induction i with
  | zero => simp [start]
  | succ i ih =>
    rw [start_succ, session_ofTrace, List.filter_append, List.map_append,
      ← session_ofTrace, ih, block_filter, List.range_succ, List.map_append]
    split <;> simp

/-- The history contains all cells of the schedule and no other transaction. -/
theorem mem : t ∈ ofTrace F.trace ↔ t.sid < S ∧ t.idx < n := by
  rw [trace, mem_def, session]
  split <;> simp_all

/-- At each identifier in the history, the transaction is the one in the schedule. -/
theorem txn (ht : t ∈ ofTrace F.trace) : (ofTrace F.trace).txn t = F.transaction t := by
  obtain ⟨hs,hn⟩ := mem.mp ht
  simp [History.txn, trace, session, hs, List.getD_eq_getElem?_getD, hn]

end Schedule

end IsolationMonitoring.SI.Front
