module

public import IsolationMonitoring.Isolation.Hierarchy
public import IsolationMonitoring.Checker.Online

/-!
# Verdicts with three values

`OnlineChecker.Monitors I A` makes a promise only for the inputs in `A`. In a clean input, each
external read has a writer. An online checker also sees inputs that are not clean: a reader can
arrive before its writer. This file gives a meaning to a verdict on such an input.

The meaning uses the extensions of the input. Let `A` be the set of final inputs, for example
`Targets.Clean`. The checker sees the input `l`. Later it possibly sees `l ++ w` with
`A (l ++ w)`.

## Main definitions

* `Extendable A l`: some extension of `l` is in `A`.
* `Doomed I A l`: no extension of `l` in `A` satisfies `I`.
* `Open I A l`: some extension of `l` in `A` satisfies `I`, and some extension violates `I`.
* `Verdict`: the three values `violated`, `satisfied`, and `pending`.
* `Checker κ ν`: an online checker with three verdict values.
* `Checker.Monitors C I A B`: the specification of a correct checker. The checker makes a
  promise for each input in `B`.
* `Checker.Exact C I A B`: a correct checker that reports each doomed input in `B` immediately.
* `Checker.ofFun f`: the checker that keeps all arrivals and applies the function `f`.
* `Checker.verdictOf p`: the verdict function of a test `p` that accepts or rejects an input.
* `Checker.defer C`: the checker that gives `pending` for each input with an unresolved read. For
  the other inputs, it gives the verdict of `C`.
* `Checker.toOnline C`: the checker with two values. It shows `false` only for `violated`.

## Design

* `violated` is a final statement. It is correct only if the input is doomed.
* `satisfied` is a statement about the present. It is correct only if the input is in `A` and its
  history satisfies `I`. It is not a final statement. Let the final inputs be the clean inputs.
  Then a final `satisfied` is not correct for any input that has a clean extension
  (`exists_violating_extension` in `Pending/Clean.lean`).
* `pending` is correct only if some external read has no writer. Thus a correct checker cannot use
  `pending` to hide its verdict on a clean input in `B`.
* The three items above are promises for the inputs in `B`. The specification says nothing about a
  verdict on an input that is not in `B`.
* The specification does not say when a checker reports a doomed input that has an unresolved
  read. If `C` is correct, then `C.defer` is correct for the same level and the same sets
  (`Checker.Monitors.defer`). The property `Exact` says that the report is immediate.
* `Open` and `pending` are different notions. `Open` is a property of an input and speaks about
  its extensions. `pending` is the answer of a checker. An open input in `B` can have no unresolved
  read. Then no correct checker gives `pending` for it (`lateRead_resolved_open`,
  `lateRead_resolved_satisfied`). A correct checker can give `pending` for a doomed input
  (`hiddenRc_doomed`, `hiddenRc_pending`). The examples are in `Pending/Examples.lean`.
* If `l` has no extension in `A`, then `l` is doomed. For example, an input whose history is not
  differentiated has no clean extension. A checker that does not examine such inputs can exclude
  them with the set `B`.

## Main statements

* `doomed_of_not_sat`: let each input in `A` have a differentiated history. If the history of `l`
  violates `I`, then `l` is doomed. The history of `l` can have unresolved reads.
* `Checker.Monitors.toOnline_monitors`: let `B` contain `A`, and let no input in `A` have an
  unresolved read. Then a correct checker with three values gives a correct online checker with two
  values for the inputs in `A`.
* `Checker.Monitors.verdict_violated_of_admissible`: let a correct checker give `violated` for an
  input in `B`. Then it gives `violated` for each extension that is in `A` and in `B` and has no
  unresolved read.
* `Checker.Exact.verdict_violated_append`: let an exact checker give `violated` for an input in
  `B`. Then it gives `violated` for each extension in `B`.
* `Checker.Monitors.verdict_pending`: let an input in `B` be not in `A` and not doomed. Then each
  correct checker gives `pending`.
* `Checker.Exact.verdictAfter_eq`: let two checkers be exact for the same level `I` and the same
  sets `A` and `B`. Then they give the same verdict for each input in `B` that is not in `A` or has
  no unresolved read.
-/

@[expose] public section

namespace IsolationMonitoring.Pending

open History

variable {κ ν : Type}

/-- Some extension of the input `l` is in `A`. -/
def Extendable (A : List (Arrival κ ν) → Prop) (l : List (Arrival κ ν)) : Prop :=
  ∃ w, A (l ++ w)

/--
The verdict values. The description of each value is the promise of a correct checker for an input
in the set `B` (`Checker.Monitors`). The set `A` contains the final inputs.
-/
inductive Verdict where
  /-- Each extension of the input in `A` violates the level. This value is final. -/
  | violated
  /-- The input is in `A`, and its history satisfies the level at present. -/
  | satisfied
  /--
  Some external read has no writer. The checker does not give a decision.

  This value is not the same as the property `Open`. A correct checker can give `pending` for an
  open input. A correct checker that is not exact can also give `pending` for a doomed input, and
  a doomed input is not open. In the other direction, an open input can have no unresolved read.
  Then a correct checker does not give `pending` for it.
  -/
  | pending
deriving DecidableEq, Repr

/-- An online checker with three verdict values. -/
structure Checker (κ ν : Type) where
  /-- The states. -/
  State : Type
  /-- The initial state. -/
  init : State
  /-- The step for one arrival. -/
  step : State → Arrival κ ν → State
  /-- The verdict of a state. -/
  verdict : State → Verdict

namespace Checker

/-- The state after a list of arrivals. -/
def run (C : Checker κ ν) (l : List (Arrival κ ν)) : C.State := l.foldl C.step C.init

/-- The verdict after a list of arrivals. -/
def verdictAfter (C : Checker κ ν) (l : List (Arrival κ ν)) : Verdict := C.verdict (C.run l)

/-- The checker that keeps all arrivals and applies the function `f` to them. -/
def ofFun (f : List (Arrival κ ν) → Verdict) : Checker κ ν where
  State := List (Arrival κ ν)
  init := []
  step l a := l ++ [a]
  verdict := f

theorem ofFun_run (f : List (Arrival κ ν) → Verdict) (l : List (Arrival κ ν)) :
    (ofFun f).run l = l := by
  have h : ∀ m : List (Arrival κ ν), l.foldl (fun l a => l ++ [a]) m = m ++ l := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  exact h []

@[simp] theorem ofFun_verdictAfter (f : List (Arrival κ ν) → Verdict)
    (l : List (Arrival κ ν)) : (ofFun f).verdictAfter l = f l :=
  congrArg f (ofFun_run f l)

/-- The checker with two values: the verdict is `false` only for `violated`. -/
def toOnline (C : Checker κ ν) : OnlineChecker κ ν where
  State := C.State
  init := C.init
  step := C.step
  verdict s := decide (C.verdict s ≠ .violated)

theorem toOnline_verdictAfter (C : Checker κ ν) (l : List (Arrival κ ν)) :
    C.toOnline.verdictAfter l = decide (C.verdictAfter l ≠ .violated) := rfl

end Checker

variable [DecidableEq κ] [DecidableEq ν] {I J : Level} {A A' B B' : List (Arrival κ ν) → Prop}
  {l w : List (Arrival κ ν)}

/-- The input `l` is doomed: no extension of `l` in `A` satisfies `I`. -/
def Doomed (I : Level) (A : List (Arrival κ ν) → Prop) (l : List (Arrival κ ν)) : Prop :=
  ∀ w, A (l ++ w) → ¬ ofTrace (l ++ w) ⊨ I

/--
The input `l` is open: some extension of `l` in `A` satisfies `I`, and some extension of `l` in
`A` violates `I`.

This property is not the same as the verdict `pending`. Let `B` be the inputs for which a checker
makes a promise. An open input in `B` can have no unresolved read. Then a correct checker does not
give `pending` for it. In the other direction, a correct checker that is not exact can give
`pending` for an input that is doomed, and thus not open.
-/
def Open (I : Level) (A : List (Arrival κ ν) → Prop) (l : List (Arrival κ ν)) : Prop :=
  (∃ w, A (l ++ w) ∧ ofTrace (l ++ w) ⊨ I) ∧ ∃ w, A (l ++ w) ∧ ¬ ofTrace (l ++ w) ⊨ I

/-! ### Doomed inputs and open inputs -/

theorem not_doomed_iff : ¬ Doomed I A l ↔ ∃ w, A (l ++ w) ∧ ofTrace (l ++ w) ⊨ I := by
  simp [Doomed]

theorem Open.not_doomed (h : Open I A l) : ¬ Doomed I A l := not_doomed_iff.mpr h.1

theorem Open.extendable (h : Open I A l) : Extendable A l := h.1.imp fun _ hw => hw.1

/-- An input with no extension in `A` is doomed. -/
theorem doomed_of_not_extendable (h : ¬ Extendable A l) : Doomed I A l :=
  fun w hw => absurd ⟨w, hw⟩ h

/-- Each extension of a doomed input is doomed. -/
theorem Doomed.append (h : Doomed I A l) (w : List (Arrival κ ν)) : Doomed I A (l ++ w) := by
  intro w' hw'
  rw [List.append_assoc] at hw' ⊢
  exact h _ hw'

/-- An input that is doomed for a level is doomed for each stronger level. -/
theorem Doomed.mono_level (hIJ : I ≤ J) (h : Doomed I A l) : Doomed J A l :=
  fun w hw hs => h w hw (hs.mono hIJ)

/-- An input that is doomed for `A` is doomed for each smaller set of final inputs. -/
theorem Doomed.mono_inputs (hA : ∀ l, A' l → A l) (h : Doomed I A l) : Doomed I A' l :=
  fun w hw => h w (hA _ hw)

/--
**A violation without the missing writers is final.** If the history of `l` violates `I`, then
each differentiated extension of `l` violates `I`. The abstract history of `l` does not contain
the reads that have no writer in `l`. The input `l` can have such reads.
-/
theorem not_sat_append (hv : ¬ ofTrace l ⊨ I) (hd : (ofTrace (l ++ w)).Differentiated) :
    ¬ ofTrace (l ++ w) ⊨ I :=
  not_sat_of_le (ofTrace_le_of_prefix (List.prefix_append l w)) hd hv

/-- Let each input in `A` have a differentiated history. If the history of `l` violates `I`, then
`l` is doomed. -/
theorem doomed_of_not_sat (hA : ∀ l, A l → Admissible.differentiated l)
    (hv : ¬ ofTrace l ⊨ I) : Doomed I A l :=
  fun _ hw => not_sat_append hv (hA _ hw)

/-- Let each input in `A` have a differentiated history. Then an input in `A` is doomed if and only
if its history violates the level. -/
theorem doomed_iff_of_admissible (hA : ∀ l, A l → Admissible.differentiated l) (hl : A l) :
    Doomed I A l ↔ ¬ ofTrace l ⊨ I := by
  refine ⟨fun h => ?_, doomed_of_not_sat hA⟩
  have h' := h []
  rw [List.append_nil] at h'
  exact h' hl

/-- For an open input, no verdict with two values is correct for all extensions in `A`. -/
theorem Open.not_exists_bool (h : Open I A l) :
    ¬ ∃ V : List (Arrival κ ν) → Bool, ∀ w, A (l ++ w) → (V l = true ↔ ofTrace (l ++ w) ⊨ I) := by
  rintro ⟨V, hV⟩
  obtain ⟨⟨w₁, h₁, hs⟩, w₂, h₂, hv⟩ := h
  exact hv ((hV w₂ h₂).mp ((hV w₁ h₁).mpr hs))

/-! ### The specification of a checker with three values -/

namespace Checker

/--
The checker `C` is correct for the level `I`, the final inputs `A`, and the inputs `B`. For each
input in `B`:

* if the verdict is `violated`, then the input is doomed;
* if the verdict is `satisfied`, then the input is in `A` and its history satisfies `I`;
* if the verdict is `pending`, then some external read of the input has no writer.
-/
structure Monitors (C : Checker κ ν) (I : Level) (A B : List (Arrival κ ν) → Prop) : Prop where
  /-- The verdict `violated` is final. -/
  doomed_of_violated : ∀ l, B l → C.verdictAfter l = .violated → Doomed I A l
  /-- The verdict `satisfied` is correct at present. -/
  sat_of_satisfied : ∀ l, B l → C.verdictAfter l = .satisfied → A l ∧ ofTrace l ⊨ I
  /-- The verdict `pending` needs an unresolved read. -/
  unresolved_of_pending : ∀ l, B l → C.verdictAfter l = .pending → ¬ (ofTrace l).ReadsResolved

/-- The checker is correct, and it reports each doomed input in `B` immediately. -/
def Exact (C : Checker κ ν) (I : Level) (A B : List (Arrival κ ν) → Prop) : Prop :=
  C.Monitors I A B ∧ ∀ l, B l → Doomed I A l → C.verdictAfter l = .violated

variable {C C' : Checker κ ν}

/-- A checker that is correct for the inputs `B` is correct for each smaller set `B'`. The set `A`
of final inputs does not change. -/
theorem Monitors.mono (h : C.Monitors I A B) (hB : ∀ l, B' l → B l) : C.Monitors I A B' :=
  ⟨fun l hl => h.1 l (hB l hl), fun l hl => h.2 l (hB l hl), fun l hl => h.3 l (hB l hl)⟩

/-- A checker that is exact for the inputs `B` is exact for each smaller set `B'`. The set `A` of
final inputs does not change. -/
theorem Exact.mono (h : C.Exact I A B) (hB : ∀ l, B' l → B l) : C.Exact I A B' :=
  ⟨h.1.mono hB, fun l hl => h.2 l (hB l hl)⟩

/-- Let an input be in `A` and in `B`, and let it have no unresolved read. Then the verdict of a
correct checker is `violated` if and only if the history violates the level. -/
theorem Monitors.violated_iff_of_admissible (h : C.Monitors I A B)
    (hr : (ofTrace l).ReadsResolved) (hl : A l) (hB : B l) :
    C.verdictAfter l = .violated ↔ ¬ ofTrace l ⊨ I := by
  refine ⟨fun hv hs => h.1 l hB hv [] (by simpa using hl) (by simpa using hs), fun hv => ?_⟩
  cases hc : C.verdictAfter l with
  | violated => rfl
  | satisfied => exact absurd (h.2 l hB hc).2 hv
  | pending => exact absurd hr (h.3 l hB hc)

/-- Let an input be in `A` and in `B`, and let it have no unresolved read. If its history satisfies
the level, then the verdict of a correct checker is `satisfied`. -/
theorem Monitors.verdict_satisfied (h : C.Monitors I A B) (hr : (ofTrace l).ReadsResolved)
    (hl : A l) (hB : B l) (hs : ofTrace l ⊨ I) : C.verdictAfter l = .satisfied := by
  cases hc : C.verdictAfter l with
  | violated => exact absurd hs ((h.violated_iff_of_admissible hr hl hB).mp hc)
  | satisfied => rfl
  | pending => exact absurd hr (h.3 l hB hc)

/-- Let `B` contain `A`, and let no input in `A` have an unresolved read. Then a correct checker
with three values gives a correct online checker with two values for the inputs in `A`. -/
theorem Monitors.toOnline_monitors (h : C.Monitors I A B)
    (hr : ∀ l, A l → (ofTrace l).ReadsResolved) (hAB : ∀ l, A l → B l) :
    C.toOnline.Monitors I A := by
  intro l hl
  have := h.violated_iff_of_admissible (hr l hl) hl (hAB l hl)
  simp [toOnline_verdictAfter, this]

/-- Let a correct checker give `violated` for an input in `B`. Then it gives `violated` for each
extension that is in `A` and in `B` and has no unresolved read. -/
theorem Monitors.verdict_violated_of_admissible (h : C.Monitors I A B)
    (hr : (ofTrace (l ++ w)).ReadsResolved) (hB : B l) (hv : C.verdictAfter l = .violated)
    (hw : A (l ++ w)) (hBw : B (l ++ w)) : C.verdictAfter (l ++ w) = .violated :=
  (h.violated_iff_of_admissible hr hw hBw).mpr (h.1 l hB hv w hw)

/-- Let an exact checker give `violated` for an input in `B`. Then it gives `violated` for each
extension in `B`. The extension can have an unresolved read. -/
theorem Exact.verdict_violated_append (h : C.Exact I A B) (hB : B l)
    (hv : C.verdictAfter l = .violated) (hBw : B (l ++ w)) :
    C.verdictAfter (l ++ w) = .violated :=
  h.2 _ hBw ((h.1.1 l hB hv).append w)

/-- Let an input in `B` be not in `A` and not doomed. Then the verdict of a correct checker is
`pending`. -/
theorem Monitors.verdict_pending (h : C.Monitors I A B) (hB : B l) (hl : ¬ A l)
    (hd : ¬ Doomed I A l) : C.verdictAfter l = .pending := by
  cases hc : C.verdictAfter l with
  | violated => exact absurd (h.1 l hB hc) hd
  | satisfied => exact absurd (h.2 l hB hc).1 hl
  | pending => rfl

/-- The checker that gives `pending` for each input with an unresolved read. For the other inputs,
it gives the verdict of `C`. -/
def defer (C : Checker κ ν) : Checker κ ν :=
  .ofFun fun l => if (ofTrace l).ReadsResolved then C.verdictAfter l else .pending

theorem defer_verdictAfter (C : Checker κ ν) (l : List (Arrival κ ν)) :
    C.defer.verdictAfter l =
      if (ofTrace l).ReadsResolved then C.verdictAfter l else .pending :=
  ofFun_verdictAfter _ l

/-- If `C` is correct, then the checker that waits for all missing writers is correct for the same
level and the same sets. Thus the specification does not limit the time before a report. -/
theorem Monitors.defer (h : C.Monitors I A B) : C.defer.Monitors I A B := by
  constructor <;> intro l hB hv <;> rw [defer_verdictAfter] at hv <;>
    by_cases hr : (ofTrace l).ReadsResolved <;> simp [hr] at hv
  · exact h.1 l hB hv
  · exact h.2 l hB hv
  · exact absurd hr (h.3 l hB hv)
  · exact hr

/--
The verdict function of a test `p` that accepts or rejects an input. The verdict of a rejected
input is `violated`. The verdict of an accepted input is `satisfied` if each external read has a
writer, and `pending` if not.
-/
def verdictOf (p : List (Arrival κ ν) → Prop) [DecidablePred p] (l : List (Arrival κ ν)) :
    Verdict :=
  if p l then if (ofTrace l).ReadsResolved then .satisfied else .pending else .violated

/--
The checker of the test `p` is correct for each set `B` if two conditions hold. The test `p` rejects
only doomed inputs. Each accepted input with no unresolved read is in `A` and satisfies the level.
-/
theorem monitors_ofFun_verdictOf {p : List (Arrival κ ν) → Prop} [DecidablePred p]
    (hreject : ∀ l, ¬ p l → Doomed I A l)
    (haccept : ∀ l, p l → (ofTrace l).ReadsResolved → A l ∧ ofTrace l ⊨ I) :
    (ofFun (verdictOf p)).Monitors I A B := by
  constructor <;> intro l _ hv <;> rw [ofFun_verdictAfter, verdictOf] at hv <;>
    by_cases hp : p l <;> by_cases hr : (ofTrace l).ReadsResolved <;> simp [hp, hr] at hv
  · exact hreject l hp
  · exact hreject l hp
  · exact haccept l hp hr
  · exact hr

/--
The checker of the test `p` is exact for each set `B` if two conditions hold. The test `p` rejects
an input if and only if the input is doomed. Each accepted input with no unresolved read is in `A`
and satisfies the level.
-/
theorem exact_ofFun_verdictOf {p : List (Arrival κ ν) → Prop} [DecidablePred p]
    (hreject : ∀ l, ¬ p l ↔ Doomed I A l)
    (haccept : ∀ l, p l → (ofTrace l).ReadsResolved → A l ∧ ofTrace l ⊨ I) :
    (ofFun (verdictOf p)).Exact I A B :=
  ⟨monitors_ofFun_verdictOf (fun l => (hreject l).mp) haccept, fun l _ hd => by
    simp [verdictOf, (hreject l).mpr hd]⟩

/--
Let two checkers be exact for the same level `I` and the same sets `A` and `B`. Let `l` be an input
in `B`. If `l` is in `A`, let it have no unresolved read. Then the two checkers give the same
verdict for `l`.
-/
theorem Exact.verdictAfter_eq (h : C.Exact I A B) (h' : C'.Exact I A B)
    (hr : A l → (ofTrace l).ReadsResolved) (hB : B l) :
    C.verdictAfter l = C'.verdictAfter l := by
  by_cases hd : Doomed I A l
  · rw [h.2 l hB hd, h'.2 l hB hd]
  · by_cases hl : A l
    · have key : ∀ {D : Checker κ ν}, D.Monitors I A B → D.verdictAfter l = .satisfied := by
        intro D hD
        cases hc : D.verdictAfter l with
        | violated => exact absurd (hD.1 l hB hc) hd
        | satisfied => rfl
        | pending => exact absurd (hr hl) (hD.3 l hB hc)
      rw [key h.1, key h'.1]
    · rw [h.1.verdict_pending hB hl hd, h'.1.verdict_pending hB hl hd]

end Checker

end IsolationMonitoring.Pending
