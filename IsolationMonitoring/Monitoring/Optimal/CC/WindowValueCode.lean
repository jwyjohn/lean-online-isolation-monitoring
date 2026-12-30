module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowCompact

/-!
# A code for CC windows from a larger window

On inputs in `Admissible.stale d`, the state at any depth at least `d` determines
the state at depth `d`. For `2 ≤ d`, `narrow` restricts the cells, version rows
and sources. The retained marks can refer to paths that end outside the smaller
window. For `d ≤ 1`, `narrow` returns the empty state.

With keys below `K`, sessions below `S` and values below `V`, the checker at
depth `V` admits the compact code on `Admissible.stale V`.
`usesBits_values` transfers that bound to the original checker for `d ≤ V`.
`usesBits_values_all` gives the same bit bound for all depths and name limits.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open ManyKeys Staleness

/-- For `2 ≤ d`, keep cells of lag below `d`. Keep all session rows.
Restrict the version rows and sources to the retained cells.
For `d ≤ 1`, return `State.empty`. -/
def narrow (d : ℕ) (σ : State) : State :=
  if d ≤ 1 then State.empty else
    let C := σ.cells.filter fun p => p.2 < d
    let L := C.image Prod.fst
    ⟨C, σ.paths.filter fun p => keep L p.1 ∧ p.2.1 ∈ L⟩

private theorem narrow_eq {l : List (Arrival ℕ ℕ)} {d D : ℕ} {g : Graph} {σ τ : State}
    (hd : 2 ≤ d) (hle : d ≤ D) (h : Recent d l σ.cells) (h' : Recent D l τ.cells)
    (ht : Tracks g (σ.cells.image Prod.fst) g.le σ.paths)
    (ht' : Tracks g (τ.cells.image Prod.fst) g.le τ.paths) : σ = narrow d τ := by
  have hc : (τ.cells.filter fun p => p.2 < d) = σ.cells := by
    ext ⟨x, j⟩
    rw [Finset.mem_filter, h, h']
    exact ⟨fun e => ⟨e.2, e.1.2⟩, fun e => ⟨⟨e.1.trans_le hle, e.2⟩, e.1⟩⟩
  have hl : σ.cells.image Prod.fst ⊆ τ.cells.image Prod.fst :=
    Finset.image_mono _ (by rw [← hc]; exact Finset.filter_subset _ _)
  rw [narrow, ite_eq_right (show ¬ d ≤ 1 by omega)]
  simp only [hc]
  change State.mk σ.cells σ.paths = _
  congr 1
  ext ⟨i, a, t⟩
  rw [Finset.mem_filter, ht, ht']
  refine ⟨fun ⟨hi, ha, hp⟩ => ⟨⟨?_, hl ha, hp⟩, hi, ha⟩,
    fun ⟨⟨_, _, hp⟩, hi, ha⟩ => ⟨hi, ha, hp⟩⟩
  cases i with
  | inl => rfl
  | inr => exact decide_eq_true (hl (of_decide_eq_true hi))

/-- On `Admissible.stale d`, a larger window gives the same result after restriction.
This holds also for runs that reject the input. -/
theorem run_narrow {d D : ℕ} {l : List (Arrival ℕ ℕ)}
    (hle : d ≤ D) (hw : Admissible.stale d l) :
    (windowChecker d).run l =
      ((windowChecker D).run l : Option State).map (narrow d) := by
  by_cases hD : D ≤ 1
  · simp [run_small (hle.trans hD), run_small hD, narrow, hle.trans hD]
    rfl
  have h := sim_run (show 2 ≤ D by omega) (hw.mono hle)
  by_cases hd : d ≤ 1
  · have hs := (monitors D l (hw.mono hle)).mpr
      (sat_of_fresh_one .cc hw.1.1 (hw.2.mono hd))
    rw [OnlineChecker.verdictAfter] at hs
    rw [run_small hd]
    cases he : (windowChecker D).run l with
    | none => rw [he] at hs; cases hs
    | some τ => simp [narrow, hd]; rfl
  have ht := sim_run (by omega) hw
  cases hg : checker.run l <;> cases he : (windowChecker D).run l <;>
    cases hs : (windowChecker d).run l <;> rw [hg, he] at h <;> rw [hg, hs] at ht
  · rfl
  · exact False.elim ht
  · exact False.elim h
  · exact False.elim h
  · exact False.elim h
  · exact False.elim h
  · exact False.elim ht
  · exact congrArg some (narrow_eq (by omega) hle ht.1 h.1 ht.2 h.2)

/-- For `d ≤ V`, a code with `compactBits V K V S` bits suffices for the states
of the depth `d` checker on `Admissible.stale d` with `NamesBelow S K V`. -/
theorem usesBits_values (d K V S : ℕ) (hv : d ≤ V) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (compactBits V K V S) :=
  usesBits_of_window (C := windowChecker d) (Option.map (narrow d))
    (fun _ h => run_narrow hv h.1)
    ((usesBits_compact V K S).mono fun _ h => ⟨h.1.mono hv, h.2⟩)

/-- For every depth and all name limits, `compactBits V K V S` bits suffice for
the states of the window checker on `Admissible.stale d` with `NamesBelow S K V`. -/
theorem usesBits_values_all (d K V S : ℕ) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (compactBits V K V S) :=
  (le_total d V).elim (usesBits_values d K V S) (usesBits_compact_of_le d K V S)

end IsolationMonitoring.Optimal.CC.Window
