module

public import IsolationMonitoring.Monitoring.Bits
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Bounds.Defs

/-!
# Checkers that reach a space lower bound

A correct checker reaches different states after two distinguishable inputs. A correct, exact
checker attains the minimum number of states on each subset of its class where its image is
finite. Relative exactness compares only inputs with the same admissible continuations.
The bit bounds use codes that limit the number of reached states. They give no bound on the
memory or time of an executable checker. Neither `Exact` nor `TightBits` requires correctness.

In this file, `P` is a class of inputs, `A` is the set of admissible inputs, and `I` is the level.
The class `P` is usually closed under prefixes and is a subset of `A`. The definitions do not
need these two conditions.

## Main definitions

* `OnlineChecker.Exact C I A P`: on the inputs in `P`, the checker `C` is in different states only
  after distinguishable inputs.
* `OnlineChecker.SameFutures A l₁ l₂`: the two inputs have the same admissible continuations.
* `OnlineChecker.ExactRel C I A P`: the property `Exact` for each two inputs of `P` with the same
  admissible continuations.
* `OnlineChecker.NeedsBits I A P b`: each checker that is correct on `A` needs at least `b` bits
  for the states that it reaches on `P`.
* `OnlineChecker.TightBits C I A P L c c'`: for each `n`, the states of `C` on `P n` have a code of
  `c * L n + c'` bits. Each checker correct on `A` needs at least `L n` bits on `P n`.

## Main statements

* `OnlineChecker.Exact.run_eq_iff`: let `C` be correct and exact. On `P`, the checker is in the
  same state after two inputs if and only if the inputs are not distinguishable.
* `OnlineChecker.exact_iff_forall_run_eq`: for a correct checker, this equivalence on `P` is the
  same as exactness.
* `OnlineChecker.Exact.not_distinguishable_trans`: let `C` be correct and exact. Then the relation
  "not distinguishable" is transitive on `P`.
* `OnlineChecker.not_exact_of_not_trans`: three inputs in `P` that show that "not distinguishable"
  is not transitive show that no correct checker is exact on `P`.
* `OnlineChecker.Exact.exists_state_map`: let `C` be exact and let `C'` be correct. On `P`, the
  state of `C` is a function of the state of `C'`.
* `OnlineChecker.Exact.ncard_le`: let `C` be exact and let `C'` be correct. On a set of inputs in
  `P` on which `C'` reaches a finite number of states, `C` reaches at most as many states as `C'`.
* `OnlineChecker.Exact.isLeast_ncard`: let `C` be correct on `A` and exact on `P`. On each subset
  of `P` where `C` reaches finitely many states, it attains the least such count among correct
  checkers.
* `OnlineChecker.Exact.usesBits`: let `C` be exact and let `C'` be correct. A bit bound for `C'`
  on a set of inputs in `P` is a bit bound for `C`.
* `OnlineChecker.not_distinguishable_trans_of_admissible`,
  `OnlineChecker.SameFutures.not_distinguishable_trans`: the relation "not distinguishable" is
  transitive for three inputs if each common continuation of the first and the third input is
  admissible for the second input. Inputs with the same admissible continuations satisfy this.
* `OnlineChecker.exactRel_iff`: `ExactRel` on `P` is exactness on each class of inputs of `P` with
  the same admissible continuations. Thus the statements about exact checkers apply to each such
  class (`OnlineChecker.ExactRel.run_eq_iff`, `OnlineChecker.ExactRel.ncard_le`,
  `OnlineChecker.ExactRel.usesBits`).
* `OnlineChecker.Exact.exactRel`, `OnlineChecker.ExactRel.exact`: exactness gives `ExactRel`. The
  converse holds if each two inputs of `P` have the same admissible continuations.
* `OnlineChecker.Exact.needsBits_iff`: let `C` be correct on `A` and exact on `P`. Then `b`
  is a lower bound on `P` for all checkers correct on `A` exactly when it is one for `C`.
* `OnlineChecker.ExactRel.needsBits` gives a lower bound on a larger set from the number
  of states on one class of inputs with the same admissible continuations.
* `OnlineChecker.NeedsBits.of_distinguishable`, `OnlineChecker.NeedsBits.of_distinguishable_card`:
  a family of inputs in `P` that are distinguishable in pairs gives the bits that each correct
  checker needs on `P`.
* `OnlineChecker.TightBits.usesBits`: with tight bits, a bit bound `b` of a correct checker on
  `P n` gives the bit bound `c * b + c'` for `C`.
* `OnlineChecker.TightBits.exists_code`: with `C.Monitors I A`, the upper bound supplies a correct
  checker with a finite code on each `P n`.
-/

@[expose] public section

namespace IsolationMonitoring

open History

namespace OnlineChecker

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {C C' : OnlineChecker κ ν} {I : Level}
  {A A' P P' : List (Arrival κ ν) → Prop} {l₁ l₂ l₃ : List (Arrival κ ν)}

/-! ### Distinguishable inputs -/

/-- If a correct checker is in the same state after two inputs, the inputs are not
distinguishable. -/
theorem Monitors.not_distinguishable_of_run_eq (h : C.Monitors I A) (he : C.run l₁ = C.run l₂) :
    ¬ Distinguishable I A l₁ l₂ :=
  h.not_distinguishable_of_eq he

/-! ### Exact checkers -/

/--
After two inputs in `P`, different states of `C` imply that a common continuation admissible
under `A` separates the inputs at level `I`. A checker with one state is exact on every class.
Neither `Exact` nor `TightBits` requires correctness. With `C.Monitors I A`, the converse holds.
Then `C` attains the minimum among correct checkers on each subset of `P` where its image is
finite.
-/
def Exact (C : OnlineChecker κ ν) (I : Level) (A P : List (Arrival κ ν) → Prop) : Prop :=
  ∀ l₁ l₂, P l₁ → P l₂ → C.run l₁ ≠ C.run l₂ → Distinguishable I A l₁ l₂

/-- An exact checker is in the same state after two inputs of `P` that are not
distinguishable. -/
theorem Exact.run_eq (h : C.Exact I A P) (h₁ : P l₁) (h₂ : P l₂)
    (hd : ¬ Distinguishable I A l₁ l₂) : C.run l₁ = C.run l₂ :=
  by_contra fun hne => hd (h l₁ l₂ h₁ h₂ hne)

/-- The checker is exact if it joins each two inputs of `P` that are not distinguishable. -/
theorem exact_of_run_eq
    (h : ∀ l₁ l₂, P l₁ → P l₂ → ¬ Distinguishable I A l₁ l₂ → C.run l₁ = C.run l₂) :
    C.Exact I A P :=
  fun l₁ l₂ h₁ h₂ hne => by_contra fun hd => hne (h l₁ l₂ h₁ h₂ hd)

/-- An exact checker is exact on each smaller class. -/
theorem Exact.mono (h : C.Exact I A P) (hP : ∀ l, P' l → P l) : C.Exact I A P' :=
  fun l₁ l₂ h₁ h₂ => h l₁ l₂ (hP l₁ h₁) (hP l₂ h₂)

/-- An exact checker is exact for each larger set of admissible inputs. -/
theorem Exact.mono_admissible (h : C.Exact I A P) (hA : ∀ l, A l → A' l) : C.Exact I A' P :=
  fun l₁ l₂ h₁ h₂ hne => (h l₁ l₂ h₁ h₂ hne).mono hA

/--
On inputs in `P`, equal states of `C` are equivalent to the absence of a common admissible
continuation that separates the inputs. `C.Monitors I A` gives the forward implication.
`C.Exact I A P` gives the reverse implication.
-/
theorem Exact.run_eq_iff (h : C.Exact I A P) (hm : C.Monitors I A) (h₁ : P l₁) (h₂ : P l₂) :
    C.run l₁ = C.run l₂ ↔ ¬ Distinguishable I A l₁ l₂ :=
  ⟨hm.not_distinguishable_of_run_eq, h.run_eq h₁ h₂⟩

/--
A correct checker is exact on `P` if and only if, on `P`, it is in the same state after exactly
the pairs of inputs that are not distinguishable.
-/
theorem exact_iff_forall_run_eq (hm : C.Monitors I A) :
    C.Exact I A P ↔ ∀ l₁ l₂, P l₁ → P l₂ →
      (C.run l₁ = C.run l₂ ↔ ¬ Distinguishable I A l₁ l₂) :=
  ⟨fun h _ _ h₁ h₂ => h.run_eq_iff hm h₁ h₂,
    fun h => exact_of_run_eq fun l₁ l₂ h₁ h₂ hd => (h l₁ l₂ h₁ h₂).mpr hd⟩

/-- Let `C` be correct and exact. Then the relation "not distinguishable" is transitive on
`P`. -/
theorem Exact.not_distinguishable_trans (h : C.Exact I A P) (hm : C.Monitors I A)
    (h₁ : P l₁) (h₂ : P l₂) (h₃ : P l₃) (h₁₂ : ¬ Distinguishable I A l₁ l₂)
    (h₂₃ : ¬ Distinguishable I A l₂ l₃) : ¬ Distinguishable I A l₁ l₃ :=
  hm.not_distinguishable_of_run_eq ((h.run_eq h₁ h₂ h₁₂).trans (h.run_eq h₂ h₃ h₂₃))

/--
Let three inputs in `P` show that the relation "not distinguishable" is not transitive. Then no
correct checker is exact on `P`.
-/
theorem not_exact_of_not_trans (hm : C.Monitors I A) (h₁ : P l₁) (h₂ : P l₂) (h₃ : P l₃)
    (h₁₂ : ¬ Distinguishable I A l₁ l₂) (h₂₃ : ¬ Distinguishable I A l₂ l₃)
    (h₁₃ : Distinguishable I A l₁ l₃) : ¬ C.Exact I A P :=
  fun h => h.not_distinguishable_trans hm h₁ h₂ h₃ h₁₂ h₂₃ h₁₃

/-- Let `C` be exact and let `C'` be correct. If `C'` joins two inputs of `P`, then `C` joins
them. -/
theorem Exact.run_eq_of_run_eq (h : C.Exact I A P) (hm : C'.Monitors I A) (h₁ : P l₁)
    (h₂ : P l₂) (he : C'.run l₁ = C'.run l₂) : C.run l₁ = C.run l₂ :=
  h.run_eq h₁ h₂ (hm.not_distinguishable_of_run_eq he)

/--
**The state of an exact checker is a function of the state of each correct checker.** Let `C` be
exact on `P` and let `C'` be correct. Then a function `f` gives the state of `C` from the state of
`C'` after each input in `P`.
-/
theorem Exact.exists_state_map (h : C.Exact I A P) (hm : C'.Monitors I A) :
    ∃ f : C'.State → C.State, ∀ l, P l → f (C'.run l) = C.run l := by
  classical
  refine ⟨fun s => if hs : ∃ l, P l ∧ C'.run l = s then C.run hs.choose else C.init,
    fun l hl => ?_⟩
  dsimp only
  split
  next hs => exact h.run_eq_of_run_eq hm hs.choose_spec.1 hl hs.choose_spec.2
  next hn => exact absurd ⟨l, hl, rfl⟩ hn

/-- The states of `C` on a set of inputs in `P` are the image of the states of `C'`. -/
theorem Exact.exists_image_eq (h : C.Exact I A P) (hm : C'.Monitors I A)
    {Q : Set (List (Arrival κ ν))} (hQ : ∀ l ∈ Q, P l) :
    ∃ f : C'.State → C.State, C.run '' Q = f '' (C'.run '' Q) := by
  obtain ⟨f, hf⟩ := h.exists_state_map hm
  refine ⟨f, ?_⟩
  rw [Set.image_image]
  exact Set.image_congr fun l hl => (hf l (hQ l hl)).symm

/--
Let `C` be exact on `P` and let `C'` monitor `I` on `A`. Let `Q` be a subset of `P` where `C'`
reaches finitely many states. Then `C` reaches at most as many states on `Q` as `C'`.
Neither `Exact` nor `TightBits` requires correctness of `C`. A checker with one state is exact
on every class. The minimum among correct checkers also requires `C.Monitors I A`.
-/
theorem Exact.ncard_le (h : C.Exact I A P) (hm : C'.Monitors I A)
    {Q : Set (List (Arrival κ ν))} (hQ : ∀ l ∈ Q, P l) (hfin : (C'.run '' Q).Finite) :
    (C.run '' Q).ncard ≤ (C'.run '' Q).ncard := by
  obtain ⟨f, hf⟩ := h.exists_image_eq hm hQ
  rw [hf]
  exact Set.ncard_image_le hfin

/-- With the conditions of `Exact.ncard_le`, the checker `C` reaches a finite number of states
on `Q`. -/
theorem Exact.finite_image (h : C.Exact I A P) (hm : C'.Monitors I A)
    {Q : Set (List (Arrival κ ν))} (hQ : ∀ l ∈ Q, P l) (hfin : (C'.run '' Q).Finite) :
    (C.run '' Q).Finite := by
  obtain ⟨f, hf⟩ := h.exists_image_eq hm hQ
  rw [hf]
  exact hfin.image f

/--
Let `C` monitor `I` on `A` and be exact on `P`. Let `Q` be a subset of `P` where `C` reaches
finitely many states. Among checkers correct on `A` with finite image on `Q`, `C` reaches the
fewest states on `Q`. `Monitors` puts `C` in this comparison and `Exact` gives the lower bound.
-/
theorem Exact.isLeast_ncard (h : C.Exact I A P) (hm : C.Monitors I A)
    {Q : Set (List (Arrival κ ν))} (hQ : ∀ l ∈ Q, P l) (hfin : (C.run '' Q).Finite) :
    IsLeast {n | ∃ D : OnlineChecker κ ν, D.Monitors I A ∧ (D.run '' Q).Finite ∧
      (D.run '' Q).ncard = n} (C.run '' Q).ncard := by
  refine ⟨⟨C, hm, hfin, rfl⟩, ?_⟩
  rintro _ ⟨D, hd, hf, rfl⟩
  exact h.ncard_le hd hQ hf

/-! ### Inputs with the same admissible continuations -/

/-- The two inputs have the same admissible continuations. -/
def SameFutures (A : List (Arrival κ ν) → Prop) (l₁ l₂ : List (Arrival κ ν)) : Prop :=
  ∀ w, A (l₁ ++ w) ↔ A (l₂ ++ w)

omit [DecidableEq κ] [DecidableEq ν] in
theorem SameFutures.refl (A : List (Arrival κ ν) → Prop) (l : List (Arrival κ ν)) :
    SameFutures A l l :=
  fun _ => Iff.rfl

omit [DecidableEq κ] [DecidableEq ν] in
theorem SameFutures.symm (h : SameFutures A l₁ l₂) : SameFutures A l₂ l₁ :=
  fun w => (h w).symm

omit [DecidableEq κ] [DecidableEq ν] in
theorem SameFutures.trans (h₁₂ : SameFutures A l₁ l₂) (h₂₃ : SameFutures A l₂ l₃) :
    SameFutures A l₁ l₃ :=
  fun w => (h₁₂ w).trans (h₂₃ w)

omit [DecidableEq κ] [DecidableEq ν] in
/-- Two inputs with the same admissible continuations are both admissible or both not
admissible. -/
theorem SameFutures.admissible_iff (h : SameFutures A l₁ l₂) : A l₁ ↔ A l₂ := by
  simpa using h []

omit [DecidableEq κ] [DecidableEq ν] in
/-- The same new arrivals keep the same admissible continuations. -/
theorem SameFutures.append (h : SameFutures A l₁ l₂) (w : List (Arrival κ ν)) :
    SameFutures A (l₁ ++ w) (l₂ ++ w) := by
  intro w'
  rw [List.append_assoc, List.append_assoc]
  exact h (w ++ w')

/--
Let each continuation that is admissible for `l₁` and for `l₃` be admissible for `l₂`. Then the
relation "not distinguishable" is transitive for the three inputs.
-/
theorem not_distinguishable_trans_of_admissible
    (h : ∀ w, A (l₁ ++ w) → A (l₃ ++ w) → A (l₂ ++ w))
    (h₁₂ : ¬ Distinguishable I A l₁ l₂) (h₂₃ : ¬ Distinguishable I A l₂ l₃) :
    ¬ Distinguishable I A l₁ l₃ := by
  rintro ⟨w, hw₁, hw₃, hne⟩
  have hw₂ := h w hw₁ hw₃
  have e₁₂ : ofTrace (l₁ ++ w) ⊨ I ↔ ofTrace (l₂ ++ w) ⊨ I :=
    not_not.mp fun hn => h₁₂ ⟨w, hw₁, hw₂, hn⟩
  have e₂₃ : ofTrace (l₂ ++ w) ⊨ I ↔ ofTrace (l₃ ++ w) ⊨ I :=
    not_not.mp fun hn => h₂₃ ⟨w, hw₂, hw₃, hn⟩
  exact hne (e₁₂.trans e₂₃)

/-- On inputs with the same admissible continuations, the relation "not distinguishable" is
transitive. -/
theorem SameFutures.not_distinguishable_trans (h : SameFutures A l₁ l₂)
    (h₁₂ : ¬ Distinguishable I A l₁ l₂) (h₂₃ : ¬ Distinguishable I A l₂ l₃) :
    ¬ Distinguishable I A l₁ l₃ :=
  not_distinguishable_trans_of_admissible (fun w hw₁ _ => (h w).mp hw₁) h₁₂ h₂₃

/--
Let two inputs of `P` have the same admissible continuations under `A`. Different states of `C`
imply that a common admissible continuation separates these inputs at level `I`.
This property does not require `C.Monitors I A`.
-/
def ExactRel (C : OnlineChecker κ ν) (I : Level) (A P : List (Arrival κ ν) → Prop) : Prop :=
  ∀ l₁ l₂, P l₁ → P l₂ → SameFutures A l₁ l₂ → C.run l₁ ≠ C.run l₂ → Distinguishable I A l₁ l₂

/-- An exact checker is exact on each two inputs with the same admissible continuations. -/
theorem Exact.exactRel (h : C.Exact I A P) : C.ExactRel I A P :=
  fun l₁ l₂ h₁ h₂ _ => h l₁ l₂ h₁ h₂

/-- The property `ExactRel` holds on each smaller class. -/
theorem ExactRel.mono (h : C.ExactRel I A P) (hP : ∀ l, P' l → P l) : C.ExactRel I A P' :=
  fun l₁ l₂ h₁ h₂ => h l₁ l₂ (hP l₁ h₁) (hP l₂ h₂)

/--
The property `ExactRel` on `P` is exactness on each class of inputs of `P` with the same
admissible continuations as a given input.
-/
theorem exactRel_iff : C.ExactRel I A P ↔
    ∀ l₀, C.Exact I A (fun l => P l ∧ SameFutures A l₀ l) :=
  ⟨fun h _ l₁ l₂ h₁ h₂ => h l₁ l₂ h₁.1 h₂.1 (h₁.2.symm.trans h₂.2),
    fun h l₁ l₂ h₁ h₂ hs => h l₁ l₁ l₂ ⟨h₁, SameFutures.refl A l₁⟩ ⟨h₂, hs⟩⟩

/-- Let each two inputs of `P` have the same admissible continuations. Then `ExactRel` on `P` is
exactness on `P`. -/
theorem ExactRel.exact (h : C.ExactRel I A P)
    (hP : ∀ l₁ l₂, P l₁ → P l₂ → SameFutures A l₁ l₂) : C.Exact I A P :=
  fun l₁ l₂ h₁ h₂ => h l₁ l₂ h₁ h₂ (hP l₁ l₂ h₁ h₂)

/-- The class of the inputs of `P` with the same admissible continuations as `l₀`. On this class,
`ExactRel` gives exactness, and all statements about exact checkers apply. -/
theorem ExactRel.exact_sameFutures (h : C.ExactRel I A P) (l₀ : List (Arrival κ ν)) :
    C.Exact I A (fun l => P l ∧ SameFutures A l₀ l) :=
  exactRel_iff.mp h l₀

/-- Let `C` be correct, with the property `ExactRel` on `P`. After two inputs of `P` with the
same admissible continuations, the checker is in the same state if and only if the inputs are not
distinguishable. -/
theorem ExactRel.run_eq_iff (h : C.ExactRel I A P) (hm : C.Monitors I A) (h₁ : P l₁) (h₂ : P l₂)
    (hs : SameFutures A l₁ l₂) : C.run l₁ = C.run l₂ ↔ ¬ Distinguishable I A l₁ l₂ :=
  ⟨hm.not_distinguishable_of_run_eq, fun hd => by_contra fun hne => hd (h l₁ l₂ h₁ h₂ hs hne)⟩

/-- Let `C` have the property `ExactRel` on `P` and let `C'` be correct. Let `Q` be a set of
inputs in `P` with the same admissible continuations as `l₀`, on which `C'` reaches a finite
number of states. Then `C` reaches at most as many states on `Q` as `C'`. -/
theorem ExactRel.ncard_le (h : C.ExactRel I A P) (hm : C'.Monitors I A)
    {Q : Set (List (Arrival κ ν))} {l₀ : List (Arrival κ ν)}
    (hQ : ∀ l ∈ Q, P l ∧ SameFutures A l₀ l) (hfin : (C'.run '' Q).Finite) :
    (C.run '' Q).ncard ≤ (C'.run '' Q).ncard :=
  (h.exact_sameFutures l₀).ncard_le hm hQ hfin

/-! ### Bit bounds -/

/--
Let `C` be exact on `P` and let `C'` monitor `I` on `A`. On each subset `Q` of `P`, `C` meets
each bit bound of `C'`. Neither `Exact` nor `TightBits` requires correctness of `C`. A checker
with one state is exact on every class. A minimum among correct checkers also requires
`C.Monitors I A` and a finite code on `Q`.
-/
theorem Exact.usesBits (h : C.Exact I A P) (hm : C'.Monitors I A)
    {Q : List (Arrival κ ν) → Prop} (hQ : ∀ l, Q l → P l) {b : ℕ} (hb : C'.UsesBits Q b) :
    C.UsesBits Q b := by
  classical
  obtain ⟨enc, henc⟩ := hb
  let rep : C.State → List (Arrival κ ν) := fun s =>
    if hs : ∃ l, Q l ∧ C.run l = s then hs.choose else []
  have hrep : ∀ l, Q l → Q (rep (C.run l)) ∧ C.run (rep (C.run l)) = C.run l := by
    intro l hl
    dsimp only [rep]
    split
    next hs => exact hs.choose_spec
    next hn => exact absurd ⟨l, hl, rfl⟩ hn
  refine ⟨fun s => enc (C'.run (rep s)), fun l₁ l₂ h₁ h₂ he => ?_⟩
  obtain ⟨q₁, e₁⟩ := hrep l₁ h₁
  obtain ⟨q₂, e₂⟩ := hrep l₂ h₂
  rw [← e₁, ← e₂]
  exact h.run_eq_of_run_eq hm (hQ _ q₁) (hQ _ q₂) (henc _ _ q₁ q₂ he)

/-- Let `C` have the property `ExactRel` on `P` and let `C'` be correct. A bit bound for `C'` on a
set `Q` of inputs in `P` with the same admissible continuations as `l₀` is a bit bound for `C`. -/
theorem ExactRel.usesBits (h : C.ExactRel I A P) (hm : C'.Monitors I A)
    {Q : List (Arrival κ ν) → Prop} {l₀ : List (Arrival κ ν)}
    (hQ : ∀ l, Q l → P l ∧ SameFutures A l₀ l) {b : ℕ} (hb : C'.UsesBits Q b) :
    C.UsesBits Q b :=
  (h.exact_sameFutures l₀).usesBits hm hQ hb

/--
Each checker that monitors `I` on `A` needs at least `b` bits for its states on `P`.
If no such checker has a finite code on `P`, this holds for every `b`. The upper bound in
`TightBits` excludes this case on each class when `C.Monitors I A` holds. Neither `Exact` nor
`TightBits` implies that correctness condition.
-/
def NeedsBits (I : Level) (A P : List (Arrival κ ν) → Prop) (b : ℕ) : Prop :=
  ∀ C' : OnlineChecker κ ν, C'.Monitors I A → ∀ b', C'.UsesBits P b' → b ≤ b'

/-- The bits that each correct checker needs on a class are necessary on each larger class. -/
theorem NeedsBits.mono {b : ℕ} (h : NeedsBits I A P' b) (hP : ∀ l, P' l → P l) :
    NeedsBits I A P b :=
  fun C' hm b' hb => h C' hm b' (hb.mono hP)

/-- Assume `C.ExactRel I A P`. Let `Q` lie in `P` and `P'` and admit the same
continuations under `A` for all its inputs. Suppose `M ≤ (C.run '' Q).ncard`.
Then each checker correct for `I` on `A` needs at least `Nat.clog 2 M` bits on `P'`.

For an infinite image, `Set.ncard` gives zero. For finite images, the largest class
count gives the strongest of these bounds when the maximum exists.
Different classes can share states, so the sum gives no general lower bound.
The largest count can be smaller than the number of states of `C` on `P'`. -/
theorem ExactRel.needsBits (h : C.ExactRel I A P)
    {Q : Set (List (Arrival κ ν))} {l₀ : List (Arrival κ ν)} {M : ℕ}
    (hQ : ∀ l ∈ Q, P l ∧ SameFutures A l₀ l) (hP : ∀ l ∈ Q, P' l)
    (hM : M ≤ (C.run '' Q).ncard) :
    NeedsBits I A P' (Nat.clog 2 M) := by
  intro D hm b hb
  obtain ⟨enc, he⟩ := h.usesBits hm hQ (hb.mono hP)
  have hinj : Set.InjOn enc (C.run '' Q) := by
    rintro _ ⟨l, hl, rfl⟩ _ ⟨r, hr, rfl⟩
    exact he l r hl hr
  have hc := Set.ncard_le_ncard_of_injOn enc (fun s _ => Set.mem_univ (enc s)) hinj
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  exact Nat.clog_le_of_le_pow (hM.trans hc)

/-- A family of inputs in `P` that are distinguishable in pairs, with at least `2 ^ b` indices,
shows that each correct checker needs `b` bits on `P`. -/
theorem NeedsBits.of_distinguishable_card {ι : Type*} [Fintype ι] {b : ℕ}
    (u : ι → List (Arrival κ ν)) (hP : ∀ i, P (u i))
    (hu : ∀ i j, i ≠ j → Distinguishable I A (u i) (u j)) (hb : 2 ^ b ≤ Fintype.card ι) :
    NeedsBits I A P b := by
  intro C' hm b' hb'
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hb.trans (hm.card_le_two_pow_of_distinguishable u hP hu hb'))

/-- A family of `2 ^ N` inputs in `P` that are distinguishable in pairs shows that each correct
checker needs `N` bits on `P`. -/
theorem NeedsBits.of_distinguishable {N : ℕ} (u : Fin (2 ^ N) → List (Arrival κ ν))
    (hP : ∀ i, P (u i)) (hu : ∀ i j, i ≠ j → Distinguishable I A (u i) (u j)) :
    NeedsBits I A P N :=
  fun _ hm _ hb => hm.le_bits_of_distinguishable u hP hu hb

/--
Let `C` be correct on `A` and exact on `P`. A bit lower bound on `P` holds for all checkers
correct on `A` exactly when it holds for `C`.
-/
theorem Exact.needsBits_iff (h : C.Exact I A P) (hm : C.Monitors I A) {b : ℕ} :
    NeedsBits I A P b ↔ ∀ b', C.UsesBits P b' → b ≤ b' :=
  ⟨fun hn b' hb => hn C hm b' hb,
    fun hc _ hm' b' hb => hc b' (h.usesBits hm' (fun _ hl => hl) hb)⟩

/--
For each `n`, the states that `C` reaches on `P n` have a code of `c * L n + c'` bits.
Each checker that monitors `I` on `A` needs at least `L n` bits on `P n`. These bounds concern
codes of reached states. Like `Exact`, `TightBits` does not require correctness. With
`C.Monitors I A`, the first part supplies a correct checker with a finite code on each class.
-/
def TightBits (C : OnlineChecker κ ν) (I : Level) (A : List (Arrival κ ν) → Prop) {ι : Type*}
    (P : ι → List (Arrival κ ν) → Prop) (L : ι → ℕ) (c c' : ℕ) : Prop :=
  (∀ n, C.UsesBits (P n) (c * L n + c')) ∧ ∀ n, NeedsBits I A (P n) (L n)

/-- With `C.Monitors I A`, the upper bound in `TightBits` gives a correct checker with a finite
code on each class. Thus the lower bound applies to an actual code on each class. -/
theorem TightBits.exists_code {ι : Type*} {P : ι → List (Arrival κ ν) → Prop} {L : ι → ℕ}
    {c c' : ℕ} (h : C.TightBits I A P L c c') (hm : C.Monitors I A) :
    ∃ D : OnlineChecker κ ν, D.Monitors I A ∧ ∀ n, D.UsesBits (P n) (c * L n + c') :=
  ⟨C, hm, h.1⟩

/-- With tight bits, a bit bound `b` of a correct checker `C'` on `P n` gives the bit bound
`c * b + c'` for `C`. -/
theorem TightBits.usesBits {ι : Type*} {P : ι → List (Arrival κ ν) → Prop} {L : ι → ℕ}
    {c c' : ℕ} (h : C.TightBits I A P L c c') (hm : C'.Monitors I A) {n : ι} {b : ℕ}
    (hb : C'.UsesBits (P n) b) : C.UsesBits (P n) (c * b + c') :=
  (h.1 n).mono_bits (Nat.add_le_add_right (Nat.mul_le_mul_left c (h.2 n C' hm b hb)) c')

/-- A checker with the bit bound `L n` on `P n`, where `L n` bits are necessary, has tight bits
with the constants `1` and `0`. -/
theorem TightBits.of_usesBits {ι : Type*} {P : ι → List (Arrival κ ν) → Prop} {L : ι → ℕ}
    (hu : ∀ n, C.UsesBits (P n) (L n)) (hn : ∀ n, NeedsBits I A (P n) (L n)) :
    C.TightBits I A P L 1 0 :=
  ⟨fun n => by simpa using hu n, hn⟩

end OnlineChecker

end IsolationMonitoring
