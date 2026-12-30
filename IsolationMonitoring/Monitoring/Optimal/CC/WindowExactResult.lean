module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactObserve

/-!
# Relative exactness of the CC query checker

`Query.probes` gives a finite list of tests for two window states.
Take two inputs in `Admissible.stale d` with successful window runs.
Agreement on their cells and on these tests excludes every distinguishing continuation.
Conversely, assume depth at least two and equal ordered windows.
A difference on a finite test implies that a common admissible continuation
separates the inputs.

`run_query_eq_iff_of_window` compares inputs in `Admissible.stale d` with equal
ordered windows at every depth. The sets of earlier versions can differ.
This gives `exactRel_query` for inputs with the same admissible continuations.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open OnlineChecker

namespace Query

/-- All subsets of the ordered requests for the rows of two tables.
Each subset occurs as a list in the fixed order of the requests. -/
def probes (d : ℕ) (C : Finset Cell) (B D : Table) : List (List Request) :=
  (ordered d C (B.image Prod.fst ∪ D.image Prod.fst)).sublists

/-- The two tables give equal responses to all finite tests on the given window. -/
def EqualTests (d : ℕ) (C : Finset Cell) (B D : Table) : Prop :=
  ∀ es ∈ probes d C B D, answer d C B es = answer d C D es

/-- The finite test comparison is decidable. -/
instance (d : ℕ) (C : Finset Cell) (B D : Table) : Decidable (EqualTests d C B D) := by
  unfold EqualTests
  infer_instance

variable {d : ℕ} {l r : List (Arrival ℕ ℕ)} {σ τ : State}

/-- Equal windows and agreement on the finite tests imply equal query states
for successful window runs on `Admissible.stale d`. -/
theorem run_eq_of_tests (hl : Admissible.stale d l) (hr : Admissible.stale d r)
    (hs : (windowChecker d).run l = some σ) (ht : (windowChecker d).run r = some τ)
    (hc : σ.cells = τ.cells) (he : EqualTests d σ.cells σ.paths τ.paths) :
    (queryChecker d).run l = (queryChecker d).run r := by
  rw [run_query hl,run_query hr,hs,ht]
  simp only [Option.map_some,record,← hc]
  exact congrArg some (congrArg (Ledger.mk _)
    (pack_eq_finite (support_answer _ _ _) (support_answer _ _ _) he))

/-- At depth at least two, take two inputs in `Admissible.stale d` with successful
window runs and equal ordered windows. The finite tests agree exactly when no common
admissible continuation gives different CC verdicts. -/
theorem tests_iff_of_window (hd : 2 ≤ d) (hl : Admissible.stale d l) (hr : Admissible.stale d r)
    (hw : SameWindow d l r)
    (hs : (windowChecker d).run l = some σ) (ht : (windowChecker d).run r = some τ) :
    EqualTests d σ.cells σ.paths τ.paths ↔ ¬ Distinguishable .cc (Admissible.stale d) l r := by
  constructor
  · intro he
    exact (monitors_query d).not_distinguishable_of_run_eq
      (run_eq_of_tests hl hr hs ht (hw.cells hd hl hr hs ht) he)
  intro hn es m
  have hm := List.mem_sublists.mp m
  exact answer_eq_of_window hd hl hr hw hn hs ht
    ((hidden_ordered _ _ _).1.sub fun _ h => hm.subset h)

/-- At depth at least two, for successful window runs on `Admissible.stale d`
with the same admissible futures, the finite tests agree exactly when no
common admissible continuation separates the CC verdicts. -/
theorem tests_iff (hd : 2 ≤ d) (hl : Admissible.stale d l) (hr : Admissible.stale d r)
    (hf : SameFutures (Admissible.stale d) l r)
    (hs : (windowChecker d).run l = some σ) (ht : (windowChecker d).run r = some τ) :
    EqualTests d σ.cells σ.paths τ.paths ↔ ¬ Distinguishable .cc (Admissible.stale d) l r :=
  tests_iff_of_window hd hl hr ((sameFutures_stale_iff hl hr).mp hf).1 hs ht

end Query

/-- For two inputs in `Admissible.stale d` with equal ordered windows, the query states
agree exactly when no common admissible continuation separates the CC verdicts.
This holds at every depth and permits different versions outside the windows. -/
theorem run_query_eq_iff_of_window {d : ℕ} {l r : List (Arrival ℕ ℕ)}
    (hl : Admissible.stale d l) (hr : Admissible.stale d r) (hw : SameWindow d l r) :
    (queryChecker d).run l = (queryChecker d).run r ↔
      ¬ Distinguishable .cc (Admissible.stale d) l r := by
  refine ⟨(monitors_query d).not_distinguishable_of_run_eq, fun hn => ?_⟩
  by_cases hd : d ≤ 1
  · rw [run_query hl,run_query hr,run_small hd,run_small hd]
  have hv := Query.success_iff hl hr hn
  cases hs : (windowChecker d).run l <;>
    cases ht : (windowChecker d).run r <;> rw [hs,ht] at hv
  · rw [run_query hl,run_query hr,hs,ht]
  · simp at hv
  · simp at hv
  exact Query.run_eq_of_tests hl hr hs ht (hw.cells (by omega) hl hr hs ht)
    ((Query.tests_iff_of_window (by omega) hl hr hw hs ht).mpr hn)

/-- At every depth, the CC query checker is relatively exact on `Admissible.stale d`.
For two such inputs with the same admissible continuations, different states
imply that a common admissible continuation gives different CC verdicts. -/
theorem exactRel_query (d : ℕ) :
    (queryChecker d).ExactRel .cc (Admissible.stale d) (Admissible.stale d) :=
  fun _ _ hl hr hf hne => by_contra fun hn =>
    hne ((run_query_eq_iff_of_window hl hr ((sameFutures_stale_iff hl hr).mp hf).1).mpr hn)

end IsolationMonitoring.Optimal.CC.Window
