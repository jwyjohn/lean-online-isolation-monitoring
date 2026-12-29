module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontPath

/-!
# Correctness of the front checker for Snapshot Isolation

The input has no blind overwrite. Each external read uses one of the last `d` versions.

* `Inv.update` proves that the minimum lag gives all the required path answers.
  Each older writer reaches each newer writer of the same key.
* `run_spec` gives the invariant at each successful step.
* `monitors` proves correctness for each window size and any number of keys.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Relation

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]
  {l : List (Arrival κ ν)} {a : Arrival κ ν} {σ : Core κ ν} {d i : ℕ}

private theorem find_le {p : ℕ → Bool} {n : ℕ} (hi : i < n) (hp : p i = true) :
    ∃ j, (List.range n).find? p = some j ∧ j ≤ i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · obtain ⟨j, hj, hji⟩ := ih h
      exact ⟨j, by rw [hj]; rfl, hji⟩
    · cases he : (List.range i).find? p with
      | none => exact ⟨i, by simp [hp], le_rfl⟩
      | some j => exact ⟨j, rfl, Nat.le_of_lt (List.mem_range.mp
          (List.mem_of_find?_eq_some he))⟩

namespace Inv

variable (h : Inv d l σ)
include h

/-- Under `Inv`, the next window contains the newest `d` versions after the arrival. -/
theorem nextWindow (a : Arrival κ ν) (k : κ) :
    σ.nextWindow d a k = (versions (l ++ [a]) k).take d := by
  rw [Core.nextWindow, h.window, versions_concat]
  cases a.txn.lastWrite k <;> cases d <;> simp [List.take_take]

/-- A successful update preserves the chains, the windows and the path answers. -/
theorem update (ha : Admissible.noBlindOverwrite (l ++ [a])) (hf : Fresh d (l ++ [a]))
    (hs : ofTrace (l ++ [a]) ⊨ .si) : Inv d (l ++ [a]) (σ.update d a) := by
  have hl := ((sat_concat ha h.chains h.acyclic).mp hs).1
  have hc := h.chains.concat ha hl
  refine ⟨hc, AbsHistory.Sat.acyclic_siGraph hs, fun k =>
    Core.window_update.trans (h.nextWindow a k), ?_⟩
  intro k i w r hw hi hr
  let p := fun j => decide (j + 1 < (σ.nextWindow d a k).length) && σ.path d a r k j
  simp only [Core.covers, Core.front_update, Core.nextFront, hr, ite_true]
  constructor
  · intro he
    cases hj : (List.range (d - 1)).find? p with
    | none =>
      unfold p at hj
      rw [hj] at he
      contradiction
    | some j =>
      have hji : j ≤ i := by
        unfold p at hj
        rw [hj] at he
        exact of_decide_eq_true he
      obtain ⟨t, ht⟩ := hw.newer hji
      have hp := List.find?_some hj
      simp only [p, Bool.and_eq_true] at hp
      exact ((h.path ha hl hf ht (by omega) hr).mp hp.2).of_path (hc.path hw ht hji)
  · intro he
    have hp : p i = true := by
      simp only [p, Bool.and_eq_true, decide_eq_true_eq, h.path ha hl hf hw hi hr, he, and_true]
      rwa [h.nextWindow]
    have := List.length_take_le d (versions (l ++ [a]) k)
    obtain ⟨j, hj, hji⟩ := find_le (n := d - 1) (by omega) hp
    unfold p at hj
    simp [hj, hji]

end Inv

/-- The initial state satisfies the invariant on the empty input for each window size. -/
theorem inv_nil (d : ℕ) : Inv d ([] : List (Arrival κ ν)) Core.empty := by
  refine ⟨fun _ _ _ _ hw => absurd hw.mem (notMem_empty _), ?_, ?_,
    fun hw => absurd hw.mem (notMem_empty _)⟩
  · refine acyclic_iff.mpr fun x hx => ?_
    obtain ⟨_, he, _⟩ := TransGen.head'_iff.mp hx
    exact notMem_empty _ (graph_mem he).1
  · simp [Core.empty, Core.window]

/-- After each input with no blind overwrite and arrival staleness at most `d`, the checker
reports a violation of SI or has a state that satisfies the invariant. -/
theorem run_spec (ha : Admissible.noBlindOverwrite l) (hf : Fresh d l) :
    match (checker κ ν d).run l with
    | none => ¬ ofTrace l ⊨ .si
    | some σ => Inv d l σ := by
  induction l using List.reverseRecOn with
  | nil => exact inv_nil d
  | append_singleton l a ih =>
    have h := ih (ha.of_prefix (List.prefix_append l [a])) (fresh_concat.mp hf).1
    rw [OnlineChecker.run_concat]
    cases he : (checker κ ν d).run l with
    | none =>
      rw [he] at h
      exact not_sat_of_le (ofTrace_le_of_prefix (List.prefix_append l [a])) ha.writerFirst.1 h
    | some σ =>
      rw [he] at h
      change Inv d l σ at h
      rw [show (checker κ ν d).step (some σ) a = σ.step d a from rfl, Core.step]
      by_cases ht : (σ.fork d a || σ.cycle d a) = true
      · rw [ite_eq_left ht]
        exact fun hs => (h.accept hf ha).mpr hs ht
      · rw [ite_eq_right ht]
        exact h.update ha hf ((h.accept hf ha).mp ht)

/-- For any number of keys, the front checker monitors SI on inputs with no blind overwrite
and arrival staleness at most `d`. -/
theorem monitors (d : ℕ) : (checker κ ν d).Monitors .si
    (fun l => Admissible.noBlindOverwrite l ∧ Fresh d l) := by
  rintro l ⟨ha, hf⟩
  have h := run_spec ha hf
  rw [OnlineChecker.verdictAfter]
  cases he : (checker κ ν d).run l with
  | none =>
    rw [he] at h
    exact ⟨fun he => by contradiction, fun hs => absurd hs h⟩
  | some σ =>
    rw [he] at h
    change Inv d l σ at h
    exact ⟨fun _ => ha.sat_si_iff.mpr ⟨h.chains.noFork, h.acyclic⟩, fun _ => rfl⟩

end IsolationMonitoring.SI.Front
