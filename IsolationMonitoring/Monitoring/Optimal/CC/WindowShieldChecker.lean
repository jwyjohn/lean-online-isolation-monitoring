module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowShieldStep
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowCover

/-!
# A CC checker that removes covered tags on isolated keys

`shieldChecker` restricts the table after each arrival. On `Admissible.stale d`,
`run_shield` relates its state to that of the CC window checker. This gives
correctness and transfers the bit bounds. At depth two, the two inputs of
`Cover.pair` give the same restricted state.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open OnlineChecker

/-- Apply the window step and then restrict the table with `shield`. -/
def shieldChecker (d : ℕ) : OnlineChecker ℕ ℕ where
  State := Option State
  init := some State.empty
  step o a := ((windowChecker d).step o a : Option State).map (shield d)
  verdict o := o.isSome

/-- Compare the two finite sets in each successful state. -/
instance (d : ℕ) : DecidableEq (shieldChecker d).State :=
  inferInstanceAs (DecidableEq (Option State))

private theorem shield_empty (d : ℕ) : shield d State.empty = State.empty := by
  simp only [shield, State.empty, State.mk.injEq, true_and]
  ext ⟨i, a, t⟩
  simp [Shield.normal, Shield.cut, Projection.mem_trim]

/-- On every input in `Admissible.stale d`, the checker reaches the restriction of
the original window state. Both checkers reach the violation state on rejection. -/
theorem run_shield {d : ℕ} {l : List (Arrival ℕ ℕ)} (hw : Admissible.stale d l) :
    (shieldChecker d).run l =
      ((windowChecker d).run l : Option State).map (shield d) := by
  induction l using List.reverseRecOn with
  | nil => simp [shieldChecker, windowChecker, shield_empty]
  | append_singleton l a ih =>
    rw [run_concat, run_concat, ih (hw.of_prefix (List.prefix_append _ _))]
    change Option.map _ ((windowChecker d).step _ _) = _
    by_cases hd : d ≤ 1
    · simp [windowChecker, hd, Option.map_map, Function.comp_def, shield_idem]
    cases hs : (windowChecker d).run l with
    | none => rfl
    | some σ =>
      simpa only [windowChecker, ite_eq_right hd, Option.map_some, Option.bind_some] using
        (step_shield (by omega) hw hs).symm

/-- The checker with restricted tables monitors CC on all of `Admissible.stale d`. -/
theorem monitors_shield (d : ℕ) : (shieldChecker d).Monitors .cc (Admissible.stale d) := by
  intro l hw
  rw [← monitors d l hw, verdictAfter, verdictAfter, run_shield hw]
  cases (windowChecker d).run l <;> rfl

/-- On each subclass of `Admissible.stale d`, every bit bound for the original
CC window checker holds for the checker with restricted tables. -/
theorem usesBits_shield {d b : ℕ} {P : List (Arrival ℕ ℕ) → Prop}
    (hp : ∀ l, P l → Admissible.stale d l) (hb : (windowChecker d).UsesBits P b) :
    (shieldChecker d).UsesBits P b :=
  usesBits_of_window (C := shieldChecker d) (Option.map (shield d))
    (fun l hl => run_shield (hp l hl)) hb

/-- At depth zero or one the checker with restricted tables is relatively exact
on `Admissible.stale d`. Every such input gives the same state. -/
theorem exactRel_shield_small {d : ℕ} (hd : d ≤ 1) :
    (shieldChecker d).ExactRel .cc (Admissible.stale d) (Admissible.stale d) := by
  intro l r hl hr _ h
  exact (h (by rw [run_shield hl, run_shield hr, run_small hd, run_small hd])).elim

/-- Two successful states agree if their cell tables are equal and each
path table contains all the marks of the other table. -/
theorem eq_of_tables {p q : Option State} (hp : p.isSome) (hq : q.isSome)
    (hc : (p.get hp).cells = (q.get hq).cells)
    (h₁ : (p.get hp).paths ⊆ (q.get hq).paths)
    (h₂ : (q.get hq).paths ⊆ (p.get hp).paths) : p = q := by
  rw [← Option.some_get hp, ← Option.some_get hq, Option.some.injEq]
  exact congrArg₂ State.mk hc (Finset.Subset.antisymm h₁ h₂)

/-- At depth two the two inputs of `Cover.pair` give the same restricted state. -/
theorem shield_cover_pair :
    (shieldChecker 2).run Cover.first = (shieldChecker 2).run Cover.second := by
  rw [run_shield Cover.pair.1, run_shield Cover.pair.2.1]
  refine eq_of_tables (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ <;> decide +kernel

end IsolationMonitoring.Optimal.CC.Window
