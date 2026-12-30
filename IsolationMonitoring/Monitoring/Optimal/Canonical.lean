module

public import IsolationMonitoring.Monitoring.Optimal.Basic
public import IsolationMonitoring.Monitoring.Optimal.Comparison
public import IsolationMonitoring.Monitoring.Forget.StateMap

/-!
# Canonical non-executable checkers

`Canonical.Rel` joins inputs with the same admissible continuations and the same
verdict after every common admissible continuation. `checker` uses the quotient
of this relation as its state type. It is noncomputable and is not an algorithm.
On each class of inputs with the same admissible continuations, a correct
checker reaches at least as many states as the canonical checker. Across such
classes the canonical checker can have more states than a correct checker.
`usesBits_labels` bounds this by the bits of a label.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Canonical

open History OnlineChecker

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]
variable {f b : ℕ}

/-- Inputs are related when they have the same futures and every common
admissible continuation gives the same verdict at level `I`. The relation is
used by a noncomputable checker that is not an algorithm. -/
def Rel (I : Level) (A : List (Arrival κ ν) → Prop)
    (l r : List (Arrival κ ν)) : Prop :=
  SameFutures A l r ∧
    ∀ w, A (l ++ w) →
      (ofTrace (l ++ w) ⊨ I ↔ ofTrace (r ++ w) ⊨ I)

/-- `Rel I A` is reflexive. -/
theorem rel_refl (I : Level) (A : List (Arrival κ ν) → Prop)
    (l : List (Arrival κ ν)) : Rel I A l l := by
  exact ⟨SameFutures.refl A l, fun _ _ => Iff.rfl⟩

/-- `Rel I A` is symmetric. -/
theorem rel_symm (I : Level) (A : List (Arrival κ ν) → Prop)
    {l r : List (Arrival κ ν)} (h : Rel I A l r) : Rel I A r l := by
  refine ⟨h.1.symm, ?_⟩
  intro w hw
  have hw' : A (l ++ w) := (h.1 w).mpr hw
  exact (h.2 w hw').symm

/-- `Rel I A` is transitive. -/
theorem rel_trans (I : Level) (A : List (Arrival κ ν) → Prop)
    {l r t : List (Arrival κ ν)} (h₁ : Rel I A l r) (h₂ : Rel I A r t) : Rel I A l t := by
  refine ⟨h₁.1.trans h₂.1, ?_⟩
  intro w hw
  have hw' : A (r ++ w) := (h₁.1 w).mp hw
  exact (h₁.2 w hw).trans (h₂.2 w hw')

/-- The relation `Rel I A` is stable when one equal arrival is appended. -/
theorem rel_append (I : Level) (A : List (Arrival κ ν) → Prop)
    {l r : List (Arrival κ ν)} (h : Rel I A l r) (a : Arrival κ ν) :
    Rel I A (l ++ [a]) (r ++ [a]) := by
  refine ⟨h.1.append [a], ?_⟩
  intro w hw
  have hw' : A (l ++ (a :: w)) := by
    simpa [List.append_assoc] using hw
  simpa [List.append_assoc] using h.2 (a :: w) hw'

/-- The setoid whose classes are the `Rel I A` classes. It is used by a
noncomputable checker that is not an algorithm. -/
def setoid (I : Level) (A : List (Arrival κ ν) → Prop) :
    Setoid (List (Arrival κ ν)) where
  r := Rel I A
  iseqv := ⟨rel_refl I A, rel_symm I A, rel_trans I A⟩

/-- The verdict on a canonical class. This function belongs to a noncomputable
checker that is not an algorithm. -/
noncomputable def verdict (I : Level) (A : List (Arrival κ ν) → Prop) :
    Quotient (setoid I A) → Bool :=
  by
    classical
    exact Quotient.lift (fun l => if A l then decide (ofTrace l ⊨ I) else true) (by
    intro l r h
    by_cases hl : A l
    · have hr : A r := (h.1.admissible_iff).mp hl
      simp only [hl, hr]
      congr 1
      have he : ofTrace l ⊨ I ↔ ofTrace r ⊨ I :=
        by simpa using h.2 [] (by simpa using hl)
      by_cases hp : ofTrace l ⊨ I <;> by_cases hq : ofTrace r ⊨ I <;>
        simp_all
    · have hr : ¬ A r := fun hr => hl ((h.1.admissible_iff).mpr hr)
      simp [hl, hr])

/-- The canonical checker with one state for each class of `Rel`. This definition
is noncomputable and is not an algorithm. It proves existence of a canonical
state partition only. -/
noncomputable def checker (I : Level) (A : List (Arrival κ ν) → Prop) :
    OnlineChecker κ ν :=
  Forget.quotientChecker (setoid I A)
    (fun _l _r a h => rel_append I A h a) (verdict I A)

private theorem run_eq_class (I : Level) (A : List (Arrival κ ν) → Prop)
    (l : List (Arrival κ ν)) : (checker I A).run l = Quotient.mk (setoid I A) l := by
  exact Forget.run_quotientChecker (setoid I A)
    (fun _l _r a h => rel_append I A h a) (verdict I A) l

/-- The canonical checker reaches equal states exactly for related inputs. The
checker is noncomputable and is not an algorithm. -/
theorem run_eq_iff (I : Level) (A : List (Arrival κ ν) → Prop)
    (l r : List (Arrival κ ν)) :
    (checker I A).run l = (checker I A).run r ↔ Rel I A l r := by
  rw [run_eq_class, run_eq_class]
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

/-- The canonical checker monitors `I` on every input in `A`. This checker is
noncomputable and is not an algorithm. -/
theorem monitors (I : Level) (A : List (Arrival κ ν) → Prop) :
    (checker I A).Monitors I A := by
  classical
  intro l hl
  rw [OnlineChecker.verdictAfter, run_eq_class]
  change (if A l then decide (ofTrace l ⊨ I) else true) = true ↔ _
  simp [hl]

/-- Different canonical states on a class with equal futures imply a separating
admissible continuation. The checker is noncomputable and is not an algorithm. -/
theorem exactRel (I : Level) (A P : List (Arrival κ ν) → Prop) :
    (checker I A).ExactRel I A P := by
  intro l r hl hr hf hne
  have hn : ¬ (∀ w, A (l ++ w) →
      (ofTrace (l ++ w) ⊨ I ↔ ofTrace (r ++ w) ⊨ I)) := by
    intro h
    apply hne
    exact (run_eq_iff I A l r).mpr ⟨hf, h⟩
  by_contra hnone
  apply hn
  intro w hw
  by_cases he : (ofTrace (l ++ w) ⊨ I ↔ ofTrace (r ++ w) ⊨ I)
  · exact he
  · exfalso
    apply hnone
    exact ⟨w, hw, (hf w).mp hw, he⟩

/-- A correct checker cannot join related inputs that have different canonical
states. Consequently, equal states of any correct checker imply equal canonical
states. The canonical checker is noncomputable and is not an algorithm. -/
theorem run_eq_of_run_eq (I : Level) (A : List (Arrival κ ν) → Prop)
    (D : OnlineChecker κ ν) (hm : D.Monitors I A)
    {l r : List (Arrival κ ν)} (hf : SameFutures A l r) (he : D.run l = D.run r) :
    (checker I A).run l = (checker I A).run r := by
  apply (run_eq_iff I A l r).mpr
  refine ⟨hf, ?_⟩
  intro w hw
  by_contra hne
  apply hm.not_distinguishable_of_run_eq he
  exact ⟨w, hw, (hf w).mp hw, hne⟩

/-- Labels of `f` bits that determine admissible futures add `f` bits to any
code of a correct checker on `Q`. The canonical checker is noncomputable and
is not an algorithm. -/
theorem usesBits_labels (I : Level) (A Q : List (Arrival κ ν) → Prop)
    (φ : List (Arrival κ ν) → Fin (2 ^ f))
    (hf : ∀ l r, Q l → Q r → φ l = φ r → SameFutures A l r)
    (D : OnlineChecker κ ν) (hm : D.Monitors I A) (hb : D.UsesBits Q b) :
    (checker I A).UsesBits Q (f + b) := by
  apply OnlineChecker.usesBits_add_of_labels φ
  · intro l r hl hr he hn
    exact (exactRel I A Q l r hl hr (hf l r hl hr he) hn)
  · exact hm
  · exact hb

end IsolationMonitoring.Optimal.Canonical
