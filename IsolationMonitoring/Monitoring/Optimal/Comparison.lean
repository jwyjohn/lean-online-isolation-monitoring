module

public import IsolationMonitoring.Monitoring.Optimal.Bridge
public import Mathlib.Data.Fintype.Prod

/-!
# Direct comparisons of bit counts

`WithinFactor` compares a checker with each correct checker on a family of
classes. `TightBits.withinFactor` retains the factor and the additive term
of a comparison with a lower bound. `WithinFactor.exists_least` gives the
comparison with the least code size when one correct checker has a code.

Choose one input for each state that a checker reaches on a class.
Give the input a label and the code of its state in a correct checker.
If distinct states with the same label require a distinguishing continuation,
the two codes together determine the state.

`ExactRel.usesBits_add` applies this argument when the label determines the
admissible continuations. The cost of the label is an additive term.
`ExactRel.usesBits_factor` uses a lower bound to give a factor instead.
Both results compare codes of reached states. They give no bound on step costs.
-/

@[expose] public section

namespace IsolationMonitoring.OnlineChecker

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {C D : OnlineChecker κ ν}
  {I : Level} {A P Q : List (Arrival κ ν) → Prop} {b f L M : ℕ}

/-- On each `P i`, a code of `b` bits for any checker that monitors `I` on `A`
gives a code of `c * b + c'` bits for `C`. This counts reached states. It gives
no formula for the least number of bits and no bound on step time or work space.
It does not require correctness of `C` or the existence of a finite code. -/
def WithinFactor (C : OnlineChecker κ ν) (I : Level) (A : List (Arrival κ ν) → Prop)
    {ι : Type*} (P : ι → List (Arrival κ ν) → Prop) (c c' : ℕ) : Prop :=
  ∀ i (D : OnlineChecker κ ν), D.Monitors I A → ∀ b, D.UsesBits (P i) b →
    C.UsesBits (P i) (c * b + c')

section

variable {ι : Type*} {P : ι → List (Arrival κ ν) → Prop} {c c' : ℕ}

/-- A `TightBits` comparison gives the direct comparison on the same family
with the same factor and additive term. -/
theorem TightBits.withinFactor {L : ι → ℕ} (h : C.TightBits I A P L c c') :
    C.WithinFactor I A P c c' :=
  fun _ _ hm _ hb => h.usesBits hm hb

/-- Increasing the factor or the additive term preserves the direct comparison. -/
theorem WithinFactor.mono {k k' : ℕ} (h : C.WithinFactor I A P c c')
    (hc : c ≤ k) (hc' : c' ≤ k') : C.WithinFactor I A P k k' :=
  fun i D hm b hb => (h i D hm b hb).mono_bits (Nat.add_le_add (Nat.mul_le_mul_right b hc) hc')

/-- Any selection of indices from the family keeps the factor and the additive term.
Each selected class stays unchanged. -/
theorem WithinFactor.reindex {ι' : Type*} (h : C.WithinFactor I A P c c') (e : ι' → ι) :
    C.WithinFactor I A (fun j => P (e j)) c c' :=
  fun j => h (e j)

/-- Assume the direct comparison on `P`. If a checker correct for `I` on `A` has a
code on `P i`, the correct checkers have a least code size `m` there. The states
of `C` on `P i` have a code of `c * m + c'` bits. -/
theorem WithinFactor.exists_least (h : C.WithinFactor I A P c c') {i : ι}
    (hm : D.Monitors I A) (hb : D.UsesBits (P i) b) :
    ∃ m, IsLeast {n | ∃ E : OnlineChecker κ ν, E.Monitors I A ∧ E.UsesBits (P i) n} m ∧
      C.UsesBits (P i) (c * m + c') := by
  classical
  have he : ∃ n, ∃ E : OnlineChecker κ ν, E.Monitors I A ∧ E.UsesBits (P i) n :=
    ⟨b, D, hm, hb⟩
  obtain ⟨E, hE, hc⟩ := Nat.find_spec he
  exact ⟨Nat.find he, ⟨⟨E, hE, hc⟩, fun _ hn => Nat.find_min' he hn⟩, h i E hE _ hc⟩

end

/-- Let `D` monitor `I` on `A` and use `b` bits on `Q`. Give inputs labels of `f` bits.
Suppose different states of `C` on equally labelled inputs in `Q` imply distinguishability.
Then `C` uses at most `f + b` bits on `Q`. -/
theorem usesBits_add_of_labels (φ : List (Arrival κ ν) → Fin (2 ^ f))
    (hs : ∀ l r, Q l → Q r → φ l = φ r → C.run l ≠ C.run r → Distinguishable I A l r)
    (hm : D.Monitors I A) (hb : D.UsesBits Q b) :
    C.UsesBits Q (f + b) := by
  obtain ⟨rep, hr⟩ := C.exists_run_repr Q
  obtain ⟨enc, he⟩ := hb
  obtain ⟨pair⟩ : Nonempty ((Fin (2 ^ f) × Fin (2 ^ b)) ↪ Fin (2 ^ (f + b))) :=
    Function.Embedding.nonempty_of_card_le (by simp [Nat.pow_add])
  refine ⟨fun s => pair (φ (rep s), enc (D.run (rep s))), ?_⟩
  intro l r hl hq h
  obtain ⟨hl', el⟩ := hr l hl
  obtain ⟨hq', er⟩ := hr r hq
  obtain ⟨hp, hd⟩ := Prod.mk.inj (pair.injective h)
  rw [← el, ← er]
  exact by_contra fun hn =>
    hm.not_distinguishable_of_run_eq (he _ _ hl' hq' hd) (hs _ _ hl' hq' hp hn)

/-- Let `C` have `ExactRel` on `P` for `I` and `A`. On a subclass `Q`, suppose labels of
`f` bits determine the admissible continuations. If `D` monitors `I` on `A` and uses
`b` bits on `Q`, then `C` uses at most `f + b` bits on `Q`. -/
theorem ExactRel.usesBits_add (h : C.ExactRel I A P) (hq : ∀ l, Q l → P l)
    (φ : List (Arrival κ ν) → Fin (2 ^ f))
    (hf : ∀ l r, Q l → Q r → φ l = φ r → SameFutures A l r)
    (hm : D.Monitors I A) (hb : D.UsesBits Q b) :
    C.UsesBits Q (f + b) :=
  usesBits_add_of_labels φ (fun l r hl hr he =>
    h l r (hq l hl) (hq r hr) (hf l r hl hr he)) hm hb

/-- Under the conditions of `ExactRel.usesBits_add`, let `L` be a lower bound on `Q`
for all checkers correct for `I` on `A`. If `f ≤ M * L`, a code of `b` bits for such
a checker on `Q` gives a code of `(M + 1) * b` bits for `C` on `Q`. -/
theorem ExactRel.usesBits_factor (h : C.ExactRel I A P) (hq : ∀ l, Q l → P l)
    (φ : List (Arrival κ ν) → Fin (2 ^ f))
    (hf : ∀ l r, Q l → Q r → φ l = φ r → SameFutures A l r)
    (hn : NeedsBits I A Q L) (hle : f ≤ M * L) (hm : D.Monitors I A) (hb : D.UsesBits Q b) :
    C.UsesBits Q ((M + 1) * b) := by
  rw [Nat.succ_mul]
  exact (h.usesBits_add hq φ hf hm hb).mono_bits
    (Nat.add_le_add_right (hle.trans (Nat.mul_le_mul_left M (hn D hm b hb))) b)

end IsolationMonitoring.OnlineChecker
