module

public import IsolationMonitoring.Isolation.Hierarchy
public import IsolationMonitoring.Checker.Online

/-!
# Extensions of an input

Let `A` be the set of final inputs. An extension can have an empty suffix.

## Main definitions

* `Pending.Extendable A l` means that some extension of `l` is in `A`.
* `Pending.Doomed I A l` and `NotFinal.IsBadPrefix I A l` exclude a satisfying extension in `A`.
* `NotFinal.IsGoodPrefix I A l` requires each extension in `A` to satisfy `I`.
* `Pending.Open I A l` requires two extensions in `A`. One satisfies `I` and one violates `I`.

## Main statements

* `Pending.not_doomed_iff`: an input is not doomed exactly when some extension in `A` satisfies `I`.
* `Pending.doomed_of_not_extendable` shows that an input with no extension in `A` is doomed.
* `Pending.Doomed.append` shows that each extension of a doomed input is doomed.
* `Pending.Doomed.mono_level`, `Pending.Doomed.mono_inputs`: a doomed input stays doomed for each
  stronger level and for each smaller set of final inputs.
* `Pending.not_sat_append`: each differentiated extension preserves a violation.
* `Pending.doomed_of_not_sat`: let all histories in `A` be differentiated. Then an input with a
  violation is doomed.
* `Pending.doomed_iff_of_admissible` applies when all histories in `A` are differentiated.
  An input in `A` is doomed exactly when its history violates the level.
* `Pending.Open.not_exists_bool` excludes a single Boolean verdict for all admissible
  extensions of an open input.
* `NotFinal.not_isBadPrefix_and_isGoodPrefix` excludes both properties together for inputs in `A`.
-/

@[expose] public section

namespace IsolationMonitoring

open History

variable {κ ν : Type}

namespace Pending

/-- Some extension of the input `l` is in `A`. -/
def Extendable (A : List (Arrival κ ν) → Prop) (l : List (Arrival κ ν)) : Prop :=
  ∃ w, A (l ++ w)

variable [DecidableEq κ] [DecidableEq ν] {I J : Level} {A A' : List (Arrival κ ν) → Prop}
  {l w : List (Arrival κ ν)}

/-- No extension of `l` in `A` satisfies `I`. -/
def Doomed (I : Level) (A : List (Arrival κ ν) → Prop) (l : List (Arrival κ ν)) : Prop :=
  ∀ w, A (l ++ w) → ¬ ofTrace (l ++ w) ⊨ I

/-- Some extension in `A` satisfies `I` and some extension in `A` violates `I`. -/
def Open (I : Level) (A : List (Arrival κ ν) → Prop) (l : List (Arrival κ ν)) : Prop :=
  (∃ w, A (l ++ w) ∧ ofTrace (l ++ w) ⊨ I) ∧ ∃ w, A (l ++ w) ∧ ¬ ofTrace (l ++ w) ⊨ I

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

/-- Each differentiated extension preserves a violation, even if some reads have no writer. -/
theorem not_sat_append (hv : ¬ ofTrace l ⊨ I) (hd : (ofTrace (l ++ w)).Differentiated) :
    ¬ ofTrace (l ++ w) ⊨ I :=
  not_sat_of_le (ofTrace_le_of_prefix (List.prefix_append l w)) hd hv

/-- If each input in `A` has a differentiated history, a violation makes `l` doomed. -/
theorem doomed_of_not_sat (hA : ∀ l, A l → Admissible.differentiated l)
    (hv : ¬ ofTrace l ⊨ I) : Doomed I A l :=
  fun _ hw => not_sat_append hv (hA _ hw)

/-- Let each input in `A` have a differentiated history. An input in `A` is doomed if and only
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

end Pending

namespace NotFinal

variable [DecidableEq κ] [DecidableEq ν] {l : List (Arrival κ ν)}

/-- Each admissible extension violates `I`. This also holds if no admissible extension exists. -/
def IsBadPrefix (I : Level) (A : List (Arrival κ ν) → Prop) (l : List (Arrival κ ν)) : Prop :=
  Pending.Doomed I A l

/-- Each admissible extension satisfies `I`. This also holds if no admissible extension exists. -/
def IsGoodPrefix (I : Level) (A : List (Arrival κ ν) → Prop) (l : List (Arrival κ ν)) : Prop :=
  ∀ w, A (l ++ w) → ofTrace (l ++ w) ⊨ I

/-- An admissible input cannot be a bad prefix and a good prefix at the same time. -/
theorem not_isBadPrefix_and_isGoodPrefix {I : Level} {A : List (Arrival κ ν) → Prop} (h : A l) :
    ¬ (IsBadPrefix I A l ∧ IsGoodPrefix I A l) := by
  rintro ⟨hb, hg⟩
  have h' : A (l ++ []) := by rwa [List.append_nil]
  exact hb [] h' (hg [] h')

end NotFinal

end IsolationMonitoring
