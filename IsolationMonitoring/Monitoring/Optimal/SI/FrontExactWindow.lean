module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontOptimal
public import Mathlib.Data.List.Nodup

/-!
# The admissible continuations determine each SI window

A read tests membership in the window. After an update with a new value, the window
retains the first `d - 1` values of the old window. Thus the admissible continuations
determine membership in each prefix of the window. Differentiation excludes repeated
values. The theorem `window_eq` recovers the order of the values.

For positive `d`, `written_iff` also gives agreement on the set of all versions.
An update can test if a value has a writer even after the value leaves the window.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Admissible OnlineChecker

variable {κ ν : Type} {d i n s : ℕ} {k : κ} {v z : ν} {l r : List (Arrival κ ν)}

/-- One external read in session `s`. -/
def readProbe (s : ℕ) (k : κ) (v : ν) : Arrival κ ν := ⟨s, ⟨[.read k v]⟩⟩

/-- Read a version of key `k` and write a new value in the same transaction. -/
def updateProbe (s : ℕ) (k : κ) (v z : ν) : Arrival κ ν :=
  ⟨s, ⟨[.read k v, .write k z]⟩⟩

variable [DecidableEq κ]

theorem lastWrite_updateProbe : (updateProbe s k v z).txn.lastWrite k = some z := by
  simp [updateProbe, Txn.lastWrite, Txn.bufAux]

private theorem versions_nodup (hd : (ofTrace l).Differentiated) (k : κ) :
    (versions l k).Nodup := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    obtain ⟨h, ha⟩ := differentiated_ofTrace_concat_iff.mp hd
    rw [versions_concat]
    cases he : a.txn.lastWrite k with
    | none => exact ih h
    | some v =>
      refine List.nodup_cons.mpr ⟨fun hv => ?_, ih h⟩
      obtain ⟨b, hb, hw⟩ := mem_versions.mp hv
      exact ha b hb k v hw he

variable [DecidableEq ν]

/-- A read preserves admissibility exactly when its value is in the window. -/
theorem admissible_read (hl : updateStale d l) :
    updateStale d (l ++ [readProbe s k v]) ↔ v ∈ (versions l k).take d := by
  constructor
  · intro h
    exact (fresh_concat.mp h.2).2 (k, v) List.mem_cons_self
  · intro hv
    have h := (stale_append_read_iff (s := s)).mpr ⟨⟨hl.1.writerFirst, hl.2⟩, hv⟩
    exact ⟨noBlindOverwrite_concat_iff.mpr ⟨hl.1, h.1, fun _ he => nomatch he⟩, h.2⟩

/-- An update that reads a value in the window and writes an unused value is admissible. -/
theorem admissible_update (hl : updateStale d l) (hv : v ∈ (versions l k).take d)
    (hz : z ∉ versions l k) (s : ℕ) : updateStale d (l ++ [updateProbe s k v z]) := by
  have hf : Fresh d (l ++ [updateProbe s k v z]) := by
    refine fresh_concat.mpr ⟨hl.2, fun p hp => ?_⟩
    obtain rfl : p = (k, v) := List.mem_singleton.mp hp
    exact hv
  refine ⟨noBlindOverwrite_concat_iff.mpr ⟨hl.1, hf.writerFirst ?_ ?_, ?_⟩, hf⟩
  · refine differentiated_ofTrace_concat_iff.mpr ⟨hl.1.writerFirst.1, ?_⟩
    intro b hb u w hw he
    obtain rfl : u = k := List.mem_singleton.mp (Txn.writes_of_lastWrite he)
    rw [lastWrite_updateProbe] at he
    obtain rfl := Option.some.inj he
    exact hz (mem_versions.mpr ⟨b, hb, hw⟩)
  · exact intConsistent_ofTrace_concat_iff.mpr ⟨hl.1.writerFirst.2.1, rfl⟩
  · intro u hu
    obtain rfl : u = k := List.mem_singleton.mp hu
    exact Or.inl List.mem_cons_self

private theorem mem_window (hl : updateStale d l) (hr : updateStale d r)
    (hs : SameFutures (updateStale d) l r) (hv : v ∈ (versions l k).take d) :
    v ∈ (versions r k).take d := by
  obtain ⟨s, _⟩ := exists_unused_session (l ++ r)
  exact (admissible_read hr).mp ((hs [readProbe s k v]).mp ((admissible_read hl).mpr hv))

private theorem written_imp (hd : 0 < d) (hl : updateStale d l) (hr : updateStale d r)
    (hs : SameFutures (updateStale d) l r) (hz : z ∈ versions l k) : z ∈ versions r k := by
  have hpos : 0 < ((versions l k).take d).length := by
    rw [List.length_take]
    exact lt_min hd (List.length_pos_of_mem hz)
  have hv := mem_window hl hr hs (List.mem_of_getElem? (List.getElem?_eq_getElem hpos))
  obtain ⟨s, _⟩ := exists_unused_session (l ++ r)
  by_contra hn
  have ha := (hs _).mpr (admissible_update hr hv hn s)
  obtain ⟨a, ha', he⟩ := mem_versions.mp hz
  exact (differentiated_ofTrace_concat_iff.mp ha.1.writerFirst.1).2 a ha' k z he
    lastWrite_updateProbe

/-- For positive `d`, inputs with the same admissible continuations agree on the
existence of a writer of each key and value. This includes versions outside the window. -/
theorem written_iff (hd : 0 < d) (hl : updateStale d l) (hr : updateStale d r)
    (hs : SameFutures (updateStale d) l r) (k : κ) (v : ν) :
    v ∈ versions l k ↔ v ∈ versions r k :=
  ⟨written_imp hd hl hr hs, written_imp hd hr hl hs.symm⟩

omit [DecidableEq ν] in
/-- There is a common unused value for an update of this key. -/
theorem unused_value [Infinite ν] (l r : List (Arrival κ ν)) (k : κ) :
    ∃ z, z ∉ versions l k ∧ z ∉ versions r k := by
  obtain ⟨f, _, hf⟩ := exists_unused_values (l ++ r)
  refine ⟨f 0, fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, ha, he⟩ := mem_versions.mp h
    exact (hf 0 a (List.mem_append_left _ ha) k).2 he
  · obtain ⟨a, ha, he⟩ := mem_versions.mp h
    exact (hf 0 a (List.mem_append_right _ ha) k).2 he

private theorem take_subset [Infinite ν] (m : ℕ) (hm : n + m = d)
    (hl : updateStale d l) (hr : updateStale d r) (hs : SameFutures (updateStale d) l r)
    (hv : v ∈ (versions l k).take n) : v ∈ (versions r k).take n := by
  induction m generalizing n l r with
  | zero =>
    obtain rfl : n = d := hm
    exact mem_window hl hr hs hv
  | succ m ih =>
    obtain ⟨z, hz, _⟩ := unused_value l r k
    obtain ⟨s, _⟩ := exists_unused_session (l ++ r)
    have ha := admissible_update hl (List.take_subset_take_left _ (show n ≤ d by omega) hv)
      hz s
    have he : v ≠ z := by
      rintro rfl
      exact hz (List.mem_of_mem_take hv)
    have ht := ih (n := n + 1) (by omega) ha ((hs _).mp ha) (hs.append _) (by
      simp [versions_concat, lastWrite_updateProbe, hv])
    simpa [versions_concat, lastWrite_updateProbe, he] using ht

omit [DecidableEq κ] [DecidableEq ν] in
private theorem get_iff_takes {xs : List ν} (h : xs.Nodup) :
    xs[i]? = some v ↔ v ∈ xs.take (i + 1) ∧ v ∉ xs.take i := by
  have mem (n : ℕ) : v ∈ xs.take n ↔ ∃ j < n, xs[j]? = some v := by
    constructor
    · intro hv
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hv
      have hn := (List.getElem?_eq_some_iff.mp hj).1.trans_le (List.length_take_le _ _)
      exact ⟨j, hn, (List.getElem?_take_of_lt hn).symm.trans hj⟩
    · rintro ⟨j, hj, he⟩
      exact List.mem_of_getElem? ((List.getElem?_take_of_lt hj).trans he)
  rw [mem, mem]
  constructor
  · rintro he
    refine ⟨⟨i, Nat.lt_succ_self _, he⟩, ?_⟩
    rintro ⟨j, hj, hv⟩
    exact List.nodup_iff_getElem?_ne_getElem?.mp h j i hj
      (List.getElem?_eq_some_iff.mp he).1 (hv.trans he.symm)
  · rintro ⟨⟨j, hj, hv⟩, hn⟩
    have he : j = i := by
      have : ¬ j < i := fun hlt => hn ⟨j, hlt, hv⟩
      omega
    rwa [← he]

/-- For infinitely many values, the same admissible continuations give equal ordered
windows. This holds also for inputs that violate SI. -/
theorem window_eq [Infinite ν] (hl : updateStale d l) (hr : updateStale d r)
    (hs : SameFutures (updateStale d) l r) (k : κ) :
    (versions l k).take d = (versions r k).take d := by
  have mem (n : ℕ) (hn : n ≤ d) (v : ν) :
      v ∈ (versions l k).take n ↔ v ∈ (versions r k).take n :=
    ⟨take_subset (d - n) (by omega) hl hr hs, take_subset (d - n) (by omega) hr hl hs.symm⟩
  apply List.ext_getElem?
  intro i
  by_cases hi : i < d
  · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi]
    apply Option.ext
    intro v
    rw [get_iff_takes (versions_nodup hl.1.writerFirst.1 k),
      get_iff_takes (versions_nodup hr.1.writerFirst.1 k), mem _ hi, mem i hi.le]
  · simp [hi]

end IsolationMonitoring.SI.Front
