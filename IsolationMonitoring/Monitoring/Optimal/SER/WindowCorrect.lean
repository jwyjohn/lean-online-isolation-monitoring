module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowModel

/-!
# Correctness of the SER window checker

For inputs in `Admissible.updateStale d`, `run_spec` relates each run to the run of the
full SER port checker. The two runs reject together. After acceptance the windows and
the retained paths satisfy `Inv`. The theorem `monitors` transfers correctness from
`SER.monitors_noBlindOverwrite`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open History Admissible

variable {d : ℕ} {l : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ} {σ : State} {c c' : Core}

/-- If the port checker accepts the extension in `updateStale d`, the new windows and
the restriction of the new paths satisfy the invariant. -/
theorem Inv.concat (h : Inv d l σ c) (ha : updateStale d (l ++ [a]))
    (hr : serChecker.run (l ++ [a]) = some c') :
    Inv d (l ++ [a]) (State.trim (σ.next d a) c') c' := by
  obtain ⟨hac, hm⟩ := (SER.run_spec ha.1.noLateWriter).2 _ hr
  have hn := AbsHistory.noFork_of_acyclic_serGraph hac
  refine ⟨hm, h.chains.concat ha.1 (h.chains.latest ha.1 hn), h.next_slots a, ?_⟩
  intro x q
  rw [Core.reach, decide_eq_true_eq]
  simp only [State.trim, State.live, Finset.mem_filter]
  rw [and_comm, and_assoc]

/-- On inputs without a blind overwrite and with staleness at most `d`, both checkers
reject or both accept with equal answers on the retained ports. -/
theorem run_spec (hl : updateStale d l) :
    ((checker d).run l = none ∧ serChecker.run l = none) ∨
      ∃ σ c, (checker d).run l = some σ ∧ serChecker.run l = some c ∧ Inv d l σ c := by
  induction l using List.reverseRecOn with
  | nil =>
    refine .inr ⟨⟨∅, ∅⟩, Core.empty, rfl, rfl, model_empty, ?_, ?_, ?_⟩
    · exact fun _ _ _ _ hw => absurd hw.mem (notMem_empty _)
    · simp
    · simp [State.live]
  | append_singleton l a ih =>
    rw [OnlineChecker.run_concat]
    rcases ih (hl.of_prefix (List.prefix_append _ _)) with ⟨hs, hc⟩ | ⟨σ, c, hs, hc, h⟩
    · rw [hs, run_concat_of_none hc]
      exact .inl ⟨rfl, rfl⟩
    · rw [hs, show (checker d).step (some σ) a = σ.step d a from rfl,
        h.step hl, ← run_concat_of_some hc]
      cases he : serChecker.run (l ++ [a]) with
      | none => exact .inl ⟨rfl, rfl⟩
      | some c' => exact .inr ⟨_, c', rfl, rfl, h.concat hl he⟩

/-- After acceptance of an input in `updateStale d`, the windows and paths describe
the input and the full port state. -/
theorem inv_run (hl : updateStale d l) (hr : (checker d).run l = some σ) :
    ∃ c, Inv d l σ c := by
  rcases run_spec hl with ⟨hs, _⟩ | ⟨τ, c, hs, _, h⟩
  · rw [hs] at hr
    cases hr
  obtain rfl := Option.some.inj (hs.symm.trans hr)
  exact ⟨c, h⟩

/-- The window checker monitors SER on inputs without a blind overwrite and with
arrival staleness at most `d`. -/
theorem monitors (d : ℕ) : (checker d).Monitors .ser (updateStale d) := by
  intro l hl
  rw [← monitors_noBlindOverwrite l hl.1, OnlineChecker.verdictAfter, OnlineChecker.verdictAfter]
  rcases run_spec hl with ⟨hs, hc⟩ | ⟨_, _, hs, hc, _⟩ <;> rw [hs, hc] <;> rfl

end IsolationMonitoring.Optimal.SER.Window
