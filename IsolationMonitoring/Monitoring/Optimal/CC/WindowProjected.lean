module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowProjectPush
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowBits

/-!
# A CC checker that removes key tags after each arrival

`projectChecker` applies `project` to the result of the window step. It uses two
finite sets and a violation state. `run_project` relates the two runs on every input
in `Admissible.stale d`. Thus the checker monitors CC and inherits each bit bound
for the original checker on a subclass of these inputs. `exactRel_project_small`
covers window sizes zero and one. At size two, `WindowCover` shows that the
projection can keep a key tag that no admissible continuation observes.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open OnlineChecker

/-- The CC window step followed by the deletion of key tags outside the retained set. -/
def projectChecker (d : ℕ) : OnlineChecker ℕ ℕ where
  State := Option State
  init := some State.empty
  step o a := ((windowChecker d).step o a : Option State).map (project d)
  verdict o := o.isSome

instance (d : ℕ) : DecidableEq (projectChecker d).State :=
  inferInstanceAs (DecidableEq (Option State))

private theorem project_empty (d : ℕ) : project d State.empty = State.empty := by
  simp only [project, State.empty, State.mk.injEq, true_and]
  ext ⟨i, a, t⟩
  simp [Projection.mem_trim]

/-- For each input in `Admissible.stale d`, the projected checker reaches the
projection of the original window state. Both runs give the same violation state. -/
theorem run_project {d : ℕ} {l : List (Arrival ℕ ℕ)} (hw : Admissible.stale d l) :
    (projectChecker d).run l =
      ((windowChecker d).run l : Option State).map (project d) := by
  induction l using List.reverseRecOn with
  | nil => simp [projectChecker, windowChecker, project_empty]
  | append_singleton l a ih =>
    rw [run_concat, run_concat, ih (hw.of_prefix (List.prefix_append _ _))]
    change Option.map _ ((windowChecker d).step _ _) = _
    by_cases hd : d ≤ 1
    · simp [windowChecker, hd, Option.map_map, Function.comp_def, project_idem]
    cases hs : (windowChecker d).run l with
    | none => rfl
    | some σ =>
      simpa only [windowChecker, ite_eq_right hd, Option.map_some, Option.bind_some] using
        (step_project (by omega) hw hs).symm

/-- The projected checker monitors CC on all inputs with arrival staleness `d`. -/
theorem monitors_project (d : ℕ) : (projectChecker d).Monitors .cc (Admissible.stale d) := by
  intro l hw
  rw [← monitors d l hw, verdictAfter, verdictAfter, run_project hw]
  cases (windowChecker d).run l <;> rfl

/-- On each subclass of `Admissible.stale d`, every bit bound for the original
window checker also holds for the projected checker. -/
theorem usesBits_project {d b : ℕ} {P : List (Arrival ℕ ℕ) → Prop}
    (hp : ∀ l, P l → Admissible.stale d l) (hb : (windowChecker d).UsesBits P b) :
    (projectChecker d).UsesBits P b :=
  usesBits_of_window (C := projectChecker d) (Option.map (project d))
    (fun l hl => run_project (hp l hl)) hb

/-- At window size zero or one the projected checker has one reachable state
on `Admissible.stale d`. Thus it is relatively exact on that class. -/
theorem exactRel_project_small {d : ℕ} (hd : d ≤ 1) :
    (projectChecker d).ExactRel .cc (Admissible.stale d) (Admissible.stale d) := by
  intro l r hl hr _ h
  exact (h (by rw [run_project hl, run_project hr, run_small hd, run_small hd])).elim

end IsolationMonitoring.Optimal.CC.Window
