module

public import IsolationMonitoring.Isolation.Hierarchy

/-!
# A commit order from chains of versions

With one key, the versions of a history that satisfies Serializability are chains: a transaction
that reads a version and writes the key gives the next version of the chain. This file gives a
commit order from a label of each transaction. The label has the chain (a block of the commit
order) and a position in the chain. The writer of the version with index `d` of a chain has the
position `2 * d`. A transaction that reads this version and does not write has the position
`2 * d + 1`.

## Main definitions

* `Chain.optLt blt`: the order `blt` on `Option ρ` with `none` as the least element.
* `Chain.lexCo blt tie lab`: the order by block, then by position, then by the order `tie`.

## Main statements

* `Chain.optLt_strictTotal`, `Chain.lexCo_strictTotal`: a strict total `blt` gives a strict
  total `optLt`. For `lexCo`, also require a strict total `tie`.
* `Chain.lexCo_of_some`: the order for two transactions with a label.
* `Chain.isCommitOrder_ser_of_labels`: assume both strict total orders. Let `lexCo` contain
  `so ∪ wr`. Writers have even positions and distinct labels for each key. Each read source
  writes the key. Use its block and position `p`. Give the reader position `p + 2` if it
  writes the key and `p + 1` otherwise. Then `lexCo` is a commit order for Serializability.
-/

@[expose] public section

namespace IsolationMonitoring.Chain

variable {τ ρ κ : Type*} {blt : ρ → ρ → Prop} {tie : τ → τ → Prop}
  {lab : τ → Option (ρ × ℕ)} {a b : τ}

/-- The order `blt` on `Option ρ`, with `none` as the least element. -/
def optLt (blt : ρ → ρ → Prop) : Option ρ → Option ρ → Prop
  | none, some _ => True
  | some x, some y => blt x y
  | _, none => False

/-- A strict total order extends to a strict total order with `none` as the least element. -/
theorem optLt_strictTotal [IsStrictTotalOrder ρ blt] :
    IsStrictTotalOrder (Option ρ) (optLt blt) where
  trichotomous x y hxy hyx := by
    cases x <;> cases y
    · rfl
    · exact absurd trivial hxy
    · exact absurd trivial hyx
    · exact congrArg some (Std.Trichotomous.trichotomous (r := blt) _ _ hxy hyx)
  irrefl x h := by
    cases x
    · exact h
    · exact Std.Irrefl.irrefl (r := blt) _ h
  trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> first
      | exact trivial
      | exact hxy.elim
      | exact hyz.elim
      | exact IsTrans.trans (r := blt) _ _ _ hxy hyz

/-- The block of a transaction: the first part of its label. -/
def blk (lab : τ → Option (ρ × ℕ)) (a : τ) : Option ρ := (lab a).map Prod.fst

/-- The position of a transaction in its block. It is `0` without a label. -/
def pos (lab : τ → Option (ρ × ℕ)) (a : τ) : ℕ := ((lab a).map Prod.snd).getD 0

/-- The order by block, then by position in the block, then by the order `tie`. A transaction
without a label is before each transaction with a label. -/
def lexCo (blt : ρ → ρ → Prop) (tie : τ → τ → Prop) (lab : τ → Option (ρ × ℕ)) (a b : τ) : Prop :=
  optLt blt (blk lab a) (blk lab b) ∨
    (blk lab a = blk lab b ∧ (pos lab a < pos lab b ∨ (pos lab a = pos lab b ∧ tie a b)))

/-- If `blt` and `tie` are strict total orders, `lexCo` gives a strict total order for
every choice of labels. -/
theorem lexCo_strictTotal [IsStrictTotalOrder ρ blt] [IsStrictTotalOrder τ tie]
    (lab : τ → Option (ρ × ℕ)) : IsStrictTotalOrder τ (lexCo blt tie lab) := by
  have := optLt_strictTotal (blt := blt)
  exact
    { trichotomous := fun a b hab hba => by
        have h₁ := Std.Trichotomous.trichotomous (r := optLt blt) (blk lab a) (blk lab b)
        have h₂ := Std.Trichotomous.trichotomous (r := tie) a b
        grind [lexCo]
      irrefl := fun a h => by
        have h₁ := Std.Irrefl.irrefl (r := optLt blt) (blk lab a)
        have h₂ := Std.Irrefl.irrefl (r := tie) a
        grind [lexCo]
      trans := fun a b c hab hbc => by
        have h₁ := IsTrans.trans (r := optLt blt) (blk lab a) (blk lab b) (blk lab c)
        have h₂ := IsTrans.trans (r := tie) a b c
        grind [lexCo] }

/-- The order for two transactions with a label. -/
theorem lexCo_of_some {r r' : ρ} {p p' : ℕ}
    (ha : lab a = some (r, p)) (hb : lab b = some (r', p')) :
    lexCo blt tie lab a b ↔ blt r r' ∨ (r = r' ∧ (p < p' ∨ (p = p' ∧ tie a b))) := by
  simp [lexCo, blk, pos, ha, hb, optLt]

/-- A transaction without a label is before each transaction with a label. -/
theorem lexCo_of_none_some {x : ρ × ℕ} (ha : lab a = none) (hb : lab b = some x) :
    lexCo blt tie lab a b := by
  simp [lexCo, blk, ha, hb, optLt]

/-- The order for two transactions without a label. -/
theorem lexCo_of_none_none (ha : lab a = none) (hb : lab b = none) :
    lexCo blt tie lab a b ↔ tie a b := by
  simp [lexCo, blk, pos, ha, hb, optLt]

/--
**A commit order for Serializability from labels.** Let `blt` and `tie` be strict total orders.
Let the order `lexCo` contain `so ∪ wr`.
Let each writer have an even position, and let two different writers of a key have different
labels. Let the writer of each read write the key. Let a reader of a version have the block of
the version: the position is the position of the version plus `2` if the reader writes the key,
and plus `1` if not. Then `lexCo` is a commit order for Serializability.
-/
theorem isCommitOrder_ser_of_labels {H : AbsHistory τ κ} [IsStrictTotalOrder ρ blt]
    [IsStrictTotalOrder τ tie] (hrel : H.rel ≤ lexCo blt tie lab)
    (hw : ∀ t k, H.Writes t k → ∃ r d, lab t = some (r, 2 * d))
    (hinj : ∀ t t' k, H.Writes t k → H.Writes t' k → lab t = lab t' → t = t')
    (hwr : ∀ k t₁ t₃, H.wrK k t₁ t₃ → H.Writes t₁ k)
    (hr₂ : ∀ k t₁ t₃ r p, H.wrK k t₁ t₃ → lab t₁ = some (r, p) → H.Writes t₃ k →
      lab t₃ = some (r, p + 2))
    (hr₁ : ∀ k t₁ t₃ r p, H.wrK k t₁ t₃ → lab t₁ = some (r, p) → ¬ H.Writes t₃ k →
      lab t₃ = some (r, p + 1)) :
    IsCommitOrder .ser H (lexCo blt tie lab) := by
  refine ⟨lexCo_strictTotal lab, hrel, ?_⟩
  intro t₃ j k t₁ t₂ hread hne hw₂ hp
  have hp' : lexCo blt tie lab t₂ t₃ := hp
  have hrd : H.wrK k t₁ t₃ := List.mem_of_getElem? hread
  have hw₁ := hwr k t₁ t₃ hrd
  obtain ⟨r, d, h₁⟩ := hw t₁ k hw₁
  obtain ⟨r₂, d₂, h₂⟩ := hw t₂ k hw₂
  have hlab : lab t₂ ≠ lab t₁ := fun e => hne (hinj t₂ t₁ k hw₂ hw₁ e)
  rw [lexCo_of_some h₂ h₁]
  by_cases hw₃ : H.Writes t₃ k
  · have h₃ := hr₂ k t₁ t₃ r (2 * d) hrd h₁ hw₃
    rw [lexCo_of_some h₂ h₃] at hp'
    rcases hp' with hb | ⟨rfl, hlt | ⟨heq, htie⟩⟩
    · exact Or.inl hb
    · refine Or.inr ⟨rfl, Or.inl ?_⟩
      have : d₂ ≠ d := fun e => hlab (by rw [h₂, h₁, e])
      omega
    · have e : t₂ = t₃ := hinj t₂ t₃ k hw₂ hw₃ (by rw [h₂, h₃, heq])
      exact absurd (e ▸ htie) (Std.Irrefl.irrefl (r := tie) t₃)
  · have h₃ := hr₁ k t₁ t₃ r (2 * d) hrd h₁ hw₃
    rw [lexCo_of_some h₂ h₃] at hp'
    rcases hp' with hb | ⟨rfl, hlt | ⟨heq, -⟩⟩
    · exact Or.inl hb
    · refine Or.inr ⟨rfl, Or.inl ?_⟩
      have : d₂ ≠ d := fun e => hlab (by rw [h₂, h₁, e])
      omega
    · omega

end IsolationMonitoring.Chain
