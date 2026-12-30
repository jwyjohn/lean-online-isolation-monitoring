module

public import IsolationMonitoring.Monitoring.Optimal.Bridge
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontOptimal
public import Mathlib.Data.List.Nodup

/-!
# The admissible continuations determine each SI window

Assume admissible inputs. A read tests membership in the window.
To recover the order, assume infinitely many values.
After an update with a new value, the window retains the first `d - 1` values of the old window.
Thus the admissible continuations determine membership in each prefix of the window.
Differentiation excludes repeated values. The theorem `window_eq` recovers the order.

For positive `d`, `Admissible.updateStale.written_iff` also gives agreement on the set of all
versions.
An update can test if a value has a writer even after the value leaves the window.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Admissible OnlineChecker

variable {κ ν : Type} {d i n : ℕ} {k : κ} {v : ν} {l r : List (Arrival κ ν)}
variable [DecidableEq κ] [DecidableEq ν]

omit [DecidableEq ν] in
/-- With infinitely many values, the two inputs have a common unused value for this key. -/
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
    exact Admissible.updateStale.mem_window hl hr hs hv
  | succ m ih =>
    obtain ⟨z, hz, _⟩ := unused_value l r k
    have ha := Admissible.updateStale.update_probe hl
      (List.take_subset_take_left _ (show n ≤ d by omega) hv)
      hz 0
    have he : v ≠ z := by
      rintro rfl
      exact hz (List.mem_of_mem_take hv)
    have ht := ih (n := n + 1) (by omega) ha ((hs _).mp ha) (hs.append _) (by
      simp [versions_concat, OnlineChecker.Probe.lastWrite_updateProbe, hv])
    simpa [versions_concat, OnlineChecker.Probe.lastWrite_updateProbe, he] using ht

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

/-- Assume infinitely many values and two inputs in `updateStale d`.
Equal admissible continuations imply equal ordered windows.
This holds also for inputs that violate SI. -/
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
