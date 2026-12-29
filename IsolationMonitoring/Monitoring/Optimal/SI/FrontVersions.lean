module

public import IsolationMonitoring.Monitoring.GoodArrival
public import IsolationMonitoring.Monitoring.Optimal.SI.GraphForm
public import IsolationMonitoring.Monitoring.Staleness.Basic

/-!
# Writers and children in the window for Snapshot Isolation

With no blind overwrite, each writer after the first writer of a key reads an earlier
version of that key.

* `Writer l k i w` means that `w` wrote the version with lag `i` of key `k`.
* `Chains l` relates each child to the next writer in arrival order.
* `Latest l a` means that the arrival reads exactly the newest version of each key it updates.
* `Chains.concat` extends the chains after a successful test for a fork.
* `Chains.path` gives a path from each older writer to each newer writer of a key.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Relation
open Incremental (newId)

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]
  {l : List (Arrival κ ν)} {a : Arrival κ ν} {k : κ} {i j : ℕ} {w t u : TxnId}

/-- The writer of the version with lag `i`. Lag zero is the newest version. -/
def Writer (l : List (Arrival κ ν)) (k : κ) (i : ℕ) (w : TxnId) : Prop :=
  ∃ v, (versions l k)[i]? = some v ∧ (ofTrace l).writer? k v = some w

/-- The arrival reads key `k` from the old writer `w`. -/
def Reads (l : List (Arrival κ ν)) (a : Arrival κ ν) (k : κ) (w : TxnId) : Prop :=
  ∃ v, (k, v) ∈ a.txn.extReads ∧ (ofTrace l).writer? k v = some w

/-- The children are exactly the next writers in arrival order. -/
def Chains (l : List (Arrival κ ν)) : Prop :=
  ∀ ⦃k i w t⦄, Writer l k i w →
    ((ofTrace l).toAbs.Child k w t ↔ ∃ j, i = j + 1 ∧ Writer l k j t)

/-- On a written key the reads are exactly those from the newest writer, if one exists. -/
def Latest (l : List (Arrival κ ν)) (a : Arrival κ ν) : Prop :=
  ∀ ⦃k w⦄, a.txn.Writes k → (Reads l a k w ↔ Writer l k 0 w)

/-- The writer of a version belongs to the history. -/
theorem Writer.mem (h : Writer l k i w) : w ∈ ofTrace l := by
  obtain ⟨_, _, hw⟩ := h
  exact mem_of_writer? hw

/-- The writer that supplies the read belongs to the old history. -/
theorem Reads.mem (h : Reads l a k w) : w ∈ ofTrace l := by
  obtain ⟨_, _, hw⟩ := h
  exact mem_of_writer? hw

/-- The key and lag determine the writer. -/
theorem Writer.unique (h : Writer l k i w) (h' : Writer l k i t) : w = t := by
  obtain ⟨v, hv, hw⟩ := h
  obtain ⟨b, hb, ht⟩ := h'
  obtain rfl := Option.some.inj (hv.symm.trans hb)
  exact Option.some.inj (hw.symm.trans ht)

/-- Each entry in the list of versions has a writer at its index. -/
theorem writer_of_get {v : ν} (h : (versions l k)[i]? = some v) : ∃ w, Writer l k i w := by
  have hm := mem_versions.mp (List.mem_of_getElem? h)
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (writer?_ofTrace_isSome_iff.mpr hm)
  exact ⟨w, v, h, hw⟩

/-- A writer at lag `i` implies that each lag at most `i` has a writer. -/
theorem Writer.newer (h : Writer l k i w) (hj : j ≤ i) : ∃ t, Writer l k j t := by
  obtain ⟨v, hv, _⟩ := h
  exact writer_of_get (List.getElem?_eq_getElem
    (Nat.lt_of_le_of_lt hj (List.getElem?_eq_some_iff.mp hv).1))

/-- A successful writer lookup gives a writer at some lag of the key. -/
theorem writer_lag {v : ν} (hw : (ofTrace l).writer? k v = some w) : ∃ i, Writer l k i w := by
  have hm : v ∈ versions l k :=
    mem_versions.mpr (writer?_ofTrace_isSome_iff.mp (by simp [hw]))
  obtain ⟨i, he⟩ := List.getElem?_of_mem hm
  exact ⟨i, v, he, hw⟩

/-- An old writer reaches every newer writer of its key along edges of the SI graph. -/
theorem Chains.path (h : Chains l) (hi : Writer l k i w) (hj : Writer l k j t) (he : j ≤ i) :
    ReflTransGen (ofTrace l).toAbs.siGraph w t := by
  induction i generalizing w with
  | zero =>
    obtain rfl : j = 0 := by omega
    rw [hi.unique hj]
  | succ i ih =>
    rcases Nat.lt_or_eq_of_le he with hlt | rfl
    · obtain ⟨u, hu⟩ := hi.newer (Nat.le_succ i)
      have hc := (h (t := u) hi).mpr ⟨i, rfl, hu⟩
      exact (ih hu (by omega)).head (Or.inl hc.rel)
    · rw [hi.unique hj]

/-- A chain excludes a fork. -/
theorem Chains.noFork (h : Chains l) : (ofTrace l).toAbs.NoFork := by
  intro k w t u ht hu
  obtain ⟨v, _, hv⟩ := mem_toAbs_reads.mp ht.1
  obtain ⟨i, hi⟩ := writer_lag hv
  obtain ⟨j, rfl, hj⟩ := (h hi).mp ht
  obtain ⟨j', he, hj'⟩ := (h hi).mp hu
  obtain rfl := Nat.succ.inj he
  exact hj.unique hj'

variable (ha : Admissible.noBlindOverwrite (l ++ [a]))
include ha

/-- Old reads stay unchanged. The new reads use only old writers. -/
theorem wr_concat : (ofTrace (l ++ [a])).toAbs.wrK k w t ↔
    (ofTrace l).toAbs.wrK k w t ∨ Reads l a k w ∧ t = newId l a := by
  have hg := goodArrival_of_writerFirst ha.writerFirst
  rw [ofTrace_concat, add, AbsHistory.wrK]
  by_cases e : t = newId l a
  · subst t
    rw [newId, reads_push_new hg, AbsHistory.wrK, toAbs_reads_of_notMem (nextId_notMem _ _)]
    simp only [newReads, List.mem_filterMap, resolve, Option.map_eq_some_iff, Prod.mk.injEq,
      List.not_mem_nil, false_or, and_true]
    constructor
    · rintro ⟨⟨k, v⟩, hv, u, hw, rfl, rfl⟩
      exact ⟨v, hv, hw⟩
    · rintro ⟨v, hv, hw⟩
      exact ⟨(k, v), hv, w, hw, rfl, rfl⟩
  · rw [reads_push_of_ne hg e]
    exact (or_iff_left fun h => e h.2).symm

/-- With no blind overwrite, the only new child of a writer is an arrival that
reads its version and writes the same key. -/
theorem child_concat : (ofTrace (l ++ [a])).toAbs.Child k w t ↔
    (ofTrace l).toAbs.Child k w t ∨ Reads l a k w ∧ a.txn.Writes k ∧ t = newId l a := by
  rw [AbsHistory.Child, wr_concat ha, toAbs_writes_iff]
  have le := ofTrace_le_of_prefix (List.prefix_append l [a])
  constructor
  · rintro ⟨hr | ⟨hr, rfl⟩, hw⟩
    · rw [txn_of_le le (mem_of_mem_reads hr)] at hw
      exact Or.inl ⟨hr, hw⟩
    · rw [newId, txn_ofTrace_split] at hw
      exact Or.inr ⟨hr, hw, rfl⟩
  · rintro (hc | ⟨hr, hw, rfl⟩)
    · exact ⟨Or.inl hc.1, hc.2.mono (toAbs_mono le ha.writerFirst.1)⟩
    · exact ⟨Or.inr ⟨hr, rfl⟩, by rw [newId, txn_ofTrace_split]; exact hw⟩

/-- The writers keep their lags on each key that the arrival leaves unchanged. -/
theorem writer_keep (hn : ¬ a.txn.Writes k) :
    Writer (l ++ [a]) k i w ↔ Writer l k i w := by
  have he := Txn.lastWrite_eq_none.mpr hn
  simp [Writer, versions_concat, he, writer?_ofTrace_concat ha.writerFirst.1,
    -ofTrace_concat]

/-- The arrival is the writer at lag zero on each key that it writes. -/
theorem writer_zero (hw : a.txn.Writes k) :
    Writer (l ++ [a]) k 0 w ↔ w = newId l a := by
  obtain ⟨v, he⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hw)
  simp [Writer, versions_concat, he, writer?_ofTrace_split ha.writerFirst.1 he,
    -ofTrace_concat, newId, eq_comm]

/-- On each key that the arrival writes, the lag of each old writer increases by one. -/
theorem writer_succ (hw : a.txn.Writes k) :
    Writer (l ++ [a]) k (i + 1) w ↔ Writer l k i w := by
  obtain ⟨v, he⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hw)
  have hv : ∀ b, (versions l k)[i]? = some b → a.txn.lastWrite k ≠ some b := by
    intro b hb
    obtain ⟨c, hc, hw⟩ := mem_versions.mp (List.mem_of_getElem? hb)
    exact (differentiated_ofTrace_concat_iff.mp ha.writerFirst.1).2 c hc k b hw
  simp only [Writer, versions_concat, he, Option.toList_some, List.singleton_append,
    List.getElem?_cons_succ]
  refine exists_congr fun b => and_congr_right fun hb => ?_
  rw [writer?_ofTrace_concat ha.writerFirst.1, ite_eq_right (hv b hb)]

/-- If each read by a writer uses the newest version, each previous newest writer of a
written key supplies a read. This uses the promise of no blind overwrite. -/
theorem latest_of_reads (hr : ∀ {k w}, a.txn.Writes k → Reads l a k w → Writer l k 0 w) :
    Latest l a := by
  intro k w hw
  refine ⟨hr hw, fun hv => ?_⟩
  rcases ha.2 l a (List.prefix_refl _) k hw with hread | hn
  · obtain ⟨⟨k, v⟩, he, rfl⟩ := List.mem_map.mp hread
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp
      ((goodArrival_of_writerFirst ha.writerFirst).reads (k, v) he)
    have h : Reads l a k t := ⟨v, he, ht⟩
    rwa [hv.unique (hr hw h)]
  · obtain ⟨v, he, _⟩ := hv
    obtain ⟨b, hb, hw⟩ := mem_versions.mp (List.mem_of_getElem? he)
    exact absurd (Txn.writes_of_lastWrite hw) (hn b hb)

/-- With writer chains and no blind overwrite, an extension without a fork
satisfies `Latest`. -/
theorem Chains.latest (h : Chains l) (hf : (ofTrace (l ++ [a])).toAbs.NoFork) :
    Latest l a := by
  apply latest_of_reads ha
  intro k w hw hr
  obtain ⟨v, he, hv⟩ := hr
  obtain ⟨i, hi⟩ := writer_lag hv
  cases i with
  | zero => exact hi
  | succ i =>
    obtain ⟨t, ht⟩ := hi.newer (Nat.le_succ i)
    have hc := (h (t := t) hi).mpr ⟨i, rfl, ht⟩
    exact absurd (hf k w t (newId l a) ((child_concat ha).mpr (Or.inl hc))
      ((child_concat ha).mpr (Or.inr ⟨⟨v, he, hv⟩, hw, rfl⟩))) (ne_nextId_of_mem ht.mem)

/-- With no blind overwrite, extending the newest versions keeps all the chains. -/
theorem Chains.concat (h : Chains l) (hl : Latest l a) : Chains (l ++ [a]) := by
  intro k i w t hi
  rw [child_concat ha]
  by_cases hw : a.txn.Writes k
  · cases i with
    | zero =>
      obtain rfl := (writer_zero ha hw).mp hi
      constructor
      · rintro (hc | ⟨hr, _⟩)
        · exact absurd (writer_mem_of_mem_reads hc.1) (nextId_notMem _ _)
        · exact absurd hr.mem (nextId_notMem _ _)
      · rintro ⟨j, hj, _⟩
        omega
    | succ i =>
      have hi' := (writer_succ ha hw).mp hi
      rw [h hi', hl hw]
      cases i with
      | zero => simp [hw, hi', writer_zero ha hw]
      | succ i =>
        have hn : ¬ Writer l k 0 w := by
          intro hzero
          obtain ⟨u, hu⟩ := hi'.newer (Nat.le_succ i)
          obtain ⟨j, hj, _⟩ := (h hzero).mp ((h (t := u) hi').mpr ⟨i, rfl, hu⟩)
          omega
        simp [hn, writer_succ ha hw]
  · rw [writer_keep ha hw] at hi
    simp [hw, h hi, writer_keep ha hw]

end IsolationMonitoring.SI.Front
