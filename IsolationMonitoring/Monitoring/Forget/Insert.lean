module

public import IsolationMonitoring.Isolation.Hierarchy

/-!
# One new transaction in a commit order

An abstract history gets one new transaction `n`. No transaction reads from `n`, and `n` has no
session successor. This file puts `n` into a commit order of the old history. It gives sufficient
conditions for a commit order of the new history, for each of the six levels.

## Main definitions

* `Forget.insertAt co n D`: the order `co` with `n` at a new position. The elements of `D` that
  are not `n` are before `n`. The elements that are not in `D` and that are not `n` are after `n`.
* `Forget.AddsOne H H' n`: apart from the transaction `n`, the history `H'` has no data that `H`
  does not have. In `H'`, no transaction reads from `n`, and `n` has no session successor.

## Main statements

* `Forget.isStrictTotalOrder_insertAt`: let `co` be a strict total order, and let `D` contain each
  predecessor of its elements. Then the new order is a strict total order.
* `Forget.AddsOne.premise_of_ne`: let `n` write no key, or let `D` contain each old transaction.
  Then the new transaction adds no premise for two old transactions.
* `Forget.isCommitOrder_insertAt`: the new order is a commit order of the new history if `D` and
  the reads of `n` obey the conditions of the theorem.

## General lemmas

* `Forget.rc_le`, `Forget.le_ser`: the weakest level and the strongest level.
-/

@[expose] public section

namespace IsolationMonitoring.Forget

open Relation

variable {τ κ : Type*} {H H' : AbsHistory τ κ} {co : τ → τ → Prop} {D : τ → Prop}
  {n a b t₂ t₃ : τ} {k : κ} {j : ℕ} {I : Level}

/-! ### General lemmas -/

/-- Read Committed is the weakest level. -/
theorem rc_le (I : Level) : .rc ≤ I := by
  cases I <;> decide

/-- Serializability is the strongest level. -/
theorem le_ser (I : Level) : I ≤ .ser := by
  cases I <;> decide

/-! ### The order with a new position -/

/--
The order `co` with `n` at a new position. The elements of `D` that are not `n` are before `n`.
The elements that are not in `D` and that are not `n` are after `n`. The position of `n` in `co`
has no effect, and it has no effect if `D` contains `n`.
-/
def insertAt (co : τ → τ → Prop) (n : τ) (D : τ → Prop) : τ → τ → Prop := fun a b =>
  (a ≠ n ∧ b ≠ n ∧ co a b) ∨ (a ≠ n ∧ b = n ∧ D a) ∨ (a = n ∧ b ≠ n ∧ ¬ D b)

theorem insertAt_of_ne (ha : a ≠ n) (hb : b ≠ n) : insertAt co n D a b ↔ co a b := by
  simp [insertAt, ha, hb]

theorem insertAt_right (ha : a ≠ n) : insertAt co n D a n ↔ D a := by
  simp [insertAt, ha]

theorem insertAt_left (hb : b ≠ n) : insertAt co n D n b ↔ ¬ D b := by
  simp [insertAt, hb]

theorem not_insertAt_self : ¬ insertAt co n D n n := by
  simp [insertAt]

/-- Let `co` be a strict total order, and let `D` contain each predecessor of its elements. Then the
new order is a strict total order. -/
theorem isStrictTotalOrder_insertAt (hco : IsStrictTotalOrder τ co)
    (hD : ∀ a b, co a b → D b → D a) : IsStrictTotalOrder τ (insertAt co n D) where
  trichotomous a b hab hba := by
    have h := Std.Trichotomous.trichotomous (r := co) a b
    grind [insertAt]
  irrefl a := by
    have h := Std.Irrefl.irrefl (r := co) a
    grind [insertAt]
  trans a b c hab hbc := by
    have h := Std.Trichotomous.trichotomous (r := co) a c
    have ht := IsTrans.trans (r := co) a b c
    have h₁ := hD a b
    have h₂ := hD b c
    have h₃ := hD c a
    grind [insertAt]

/-! ### A history with one new transaction -/

/--
Apart from the transaction `n`, the history `H'` has no data that `H` does not have. The
transaction `n` has no session successor in `H'`, and no transaction of `H'` reads from it.

The fields `so_of_ne` and `writes_of_ne` go in one direction only: from `H'` to `H`. Thus an edge
or a write of `H` can be absent in `H'`. The insertion lemma does not need the other direction.
-/
structure AddsOne (H H' : AbsHistory τ κ) (n : τ) : Prop where
  /-- Each session order edge of `H'` to a transaction that is not `n` is an edge of `H`. -/
  so_of_ne : ∀ {a b}, b ≠ n → H'.so a b → H.so a b
  /-- The transaction `n` has no session successor in `H'`. -/
  so_left : ∀ {b}, ¬ H'.so n b
  /-- Each key that a transaction other than `n` writes in `H'` is a key that it writes in
  `H`. -/
  writes_of_ne : ∀ {a k}, a ≠ n → H'.Writes a k → H.Writes a k
  /-- Each transaction other than `n` has the same reads in the two histories. -/
  reads_of_ne : ∀ {a}, a ≠ n → H'.reads a = H.reads a
  /-- No transaction of `H'` reads from `n`. -/
  not_read : ∀ {a x}, x ∈ H'.reads a → x.2 ≠ n

namespace AddsOne

/-- The new transaction has no successor in `so ∪ wr`. -/
theorem ne_of_rel (h : AddsOne H H' n) (hab : H'.rel a b) : a ≠ n := by
  rintro rfl
  rcases hab with hab | hab
  · exact h.so_left hab
  · obtain ⟨x, hx, hxa⟩ := List.mem_map.mp hab
    exact h.not_read hx hxa

/-- An edge of `so ∪ wr` to an old transaction is an old edge. -/
theorem rel_of_ne (h : AddsOne H H' n) (hb : b ≠ n) (hab : H'.rel a b) : H.rel a b := by
  rcases hab with hab | hab
  · exact Or.inl (h.so_of_ne hb hab)
  · refine Or.inr ?_
    rw [AbsHistory.wr, h.reads_of_ne hb] at hab
    exact hab

/-- A path of `so ∪ wr` to an old transaction is an old path. -/
theorem transGen_of_ne (h : AddsOne H H' n) (hb : b ≠ n) (hab : TransGen H'.rel a b) :
    TransGen H.rel a b := by
  induction hab with
  | single hab => exact TransGen.single (h.rel_of_ne hb hab)
  | tail _ hcb ih => exact (ih (h.ne_of_rel hcb)).tail (h.rel_of_ne hb hcb)

/--
Let the new order be transitive. Let the new transaction write no key, or let `D` contain each old
transaction. Then the new transaction adds no premise for two old transactions.
-/
theorem premise_of_ne (h : AddsOne H H' n) [IsTrans τ (insertAt co n D)]
    (hw : (∀ k, ¬ H'.Writes n k) ∨ ∀ a, a ≠ n → D a) (h₂ : t₂ ≠ n) (h₃ : t₃ ≠ n)
    (hp : I.premise H' (insertAt co n D) t₂ t₃ j) : I.premise H co t₂ t₃ j := by
  have hstar : ∀ t', t' ≠ n → ReflTransGen (insertAt co n D) t₂ t' → ReflTransGen co t₂ t' := by
    intro t' ht' hs
    rcases reflTransGen_iff_eq_or_transGen.mp hs with rfl | hs
    · exact ReflTransGen.refl
    · rw [transGen_eq_self] at hs
      exact ReflTransGen.single ((insertAt_of_ne h₂ ht').mp hs)
  have hpc : Premise.pc H' (insertAt co n D) t₂ t₃ j → Premise.pc H co t₂ t₃ j :=
    fun ⟨t', h₁, h₄⟩ => ⟨t', hstar t' (h.ne_of_rel h₄) h₁, h.rel_of_ne h₃ h₄⟩
  cases I with
  | rc =>
    obtain ⟨i, hij, hi⟩ := hp
    exact ⟨i, hij, by rw [← h.reads_of_ne h₃]; exact hi⟩
  | ra => exact h.rel_of_ne h₃ hp
  | cc => exact h.transGen_of_ne h₃ hp
  | pc => exact hpc hp
  | si =>
    rcases hp with hp | ⟨t', y, h₁, h₄, h₅, h₆⟩
    · exact Or.inl (hpc hp)
    · have ht' : t' ≠ n := by
        rintro rfl
        rcases hw with hw | hw
        · exact hw y h₅
        · exact (insertAt_left h₃).mp h₄ (hw t₃ h₃)
      exact Or.inr ⟨t', y, hstar t' ht' h₁, (insertAt_of_ne ht' h₃).mp h₄,
        h.writes_of_ne ht' h₅, h.writes_of_ne h₃ h₆⟩
  | ser => exact (insertAt_of_ne h₂ h₃).mp hp

end AddsOne

/--
**Insertion of one transaction.** Let `AddsOne H H' n` hold, and let `co` be a commit order of `H`
for the level `I`. Put `n` after the transactions in `D` that are not `n`, and before all other
transactions. The result is a commit order of `H'` for `I` if these conditions hold:

* `D` contains each predecessor of its elements;
* `D` contains the session predecessors of `n` and the writers that `n` reads from;
* `n` writes no key, or `D` contains each transaction that is not `n`;
* each read of `n` obeys the axiom.

The last condition has this meaning. Let `n` read key `k` from `t₁`. Let `D` contain a writer `t₂`
of `k` that is not `t₁` and not `n`. Let the premise of `I` hold for `t₂` and `n` in the new order.
Then `t₂` is before `t₁` in `co`.
-/
theorem isCommitOrder_insertAt (h : AddsOne H H' n) (hco : IsCommitOrder I H co)
    (hD : ∀ a b, co a b → D b → D a) (hrel : ∀ a, H'.rel a n → D a)
    (hw : (∀ k, ¬ H'.Writes n k) ∨ ∀ a, a ≠ n → D a)
    (hr : ∀ j k t₁ t₂, (H'.reads n)[j]? = some (k, t₁) → t₂ ≠ t₁ → t₂ ≠ n → H'.Writes t₂ k →
      D t₂ → I.premise H' (insertAt co n D) t₂ n j → co t₂ t₁) :
    IsCommitOrder I H' (insertAt co n D) := by
  have hst := isStrictTotalOrder_insertAt (n := n) hco.strictTotal hD
  have hle : H'.rel ≤ insertAt co n D := by
    intro a b hab
    have ha := h.ne_of_rel hab
    by_cases hb : b = n
    · subst hb
      exact (insertAt_right ha).mpr (hrel a hab)
    · exact (insertAt_of_ne ha hb).mpr (hco.rel_le _ _ (h.rel_of_ne hb hab))
  refine ⟨hst, hle, fun t₃ j k t₁ t₂ hread hne hwr hp => ?_⟩
  have h₁ : t₁ ≠ n := h.not_read (List.mem_of_getElem? hread)
  have hser : insertAt co n D t₂ t₃ := Level.premise_mono hle (le_ser I) hp
  by_cases h₃ : t₃ = n
  · subst h₃
    have h₂ : t₂ ≠ t₃ := fun e => not_insertAt_self (e ▸ hser)
    exact (insertAt_of_ne h₂ h₁).mpr
      (hr j k t₁ t₂ hread hne h₂ hwr ((insertAt_right h₂).mp hser) hp)
  · by_cases h₂ : t₂ = n
    · subst h₂
      rcases hw with hw | hw
      · exact absurd hwr (hw k)
      · exact absurd (hw t₃ h₃) ((insertAt_left h₃).mp hser)
    · rw [h.reads_of_ne h₃] at hread
      exact (insertAt_of_ne h₂ h₁).mpr
        (hco.ax t₃ j k t₁ t₂ hread hne (h.writes_of_ne h₂ hwr) (h.premise_of_ne hw h₂ h₃ hp))

end IsolationMonitoring.Forget
