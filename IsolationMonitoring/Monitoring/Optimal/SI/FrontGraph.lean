module

public import IsolationMonitoring.Foundations.Rel

/-!
# Paths after one arrival in the graph for Snapshot Isolation

The new node `n` has no outgoing edge. Its predecessors are in `P` or `B`. Each node in `P`
also gets an edge to each node in `T`. The relation `extend` adds these edges to `R`.

* `transGen_extend` describes all paths after the addition.
* `acyclic_extend` tests if the new edges give a cycle.
* `reach_old` and `reach_new` describe paths to old targets and to the new node.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open Relation

variable {α : Type*} {R : α → α → Prop} {P T B Q : α → Prop} {n x y : α}

/-- There is a path of length zero or more from `x` to a node in `Q`. -/
def Reach (R : α → α → Prop) (x : α) (Q : α → Prop) : Prop :=
  ∃ y, ReflTransGen R x y ∧ Q y

/-- Add all edges from `P` to `T` and from `P` and `B` to `n`. -/
def extend (R : α → α → Prop) (P T B : α → Prop) (n : α) (x y : α) : Prop :=
  R x y ∨ (P x ∧ T y) ∨ ((P x ∨ B x) ∧ y = n)

/-- The new node is isolated in the old graph. It is in none of the three sets. -/
structure New (R : α → α → Prop) (P T B : α → Prop) (n : α) : Prop where
  /-- No old edge starts at the new node. -/
  out : ∀ x, ¬ R n x
  /-- No old edge ends at the new node. -/
  into : ∀ x, ¬ R x n
  /-- The new node is outside the predecessor set `P`. -/
  pred : ¬ P n
  /-- No target is the new node. -/
  target : ¬ T n
  /-- No additional predecessor is the new node. -/
  other : ¬ B n

theorem Reach.self (h : Q x) : Reach R x Q := ⟨x, .refl, h⟩

theorem Reach.of_path (h : Reach R y Q) (p : ReflTransGen R x y) : Reach R x Q := by
  obtain ⟨z, hz, hq⟩ := h
  exact ⟨z, p.trans hz, hq⟩

theorem reach_or {Q' : α → Prop} : Reach R x (fun y => Q y ∨ Q' y) ↔
    Reach R x Q ∨ Reach R x Q' := by
  simp only [Reach, and_or_left, exists_or]

theorem reach_single : Reach R x (fun u => u = y) ↔ ReflTransGen R x y := by simp [Reach]

namespace New

variable (h : New R P T B n)
include h

theorem out_extend (x : α) : ¬ extend R P T B n n x := by
  simp [extend, h.out, h.pred, h.other]

theorem old_into (p : ReflTransGen R x n) : x = n := by
  rcases p.cases_tail with rfl | ⟨z, _, he⟩
  · rfl
  · exact absurd he (h.into z)

/-- A path uses old edges only, passes from a predecessor to a target, or ends at the new
node. One edge from a predecessor to a target suffices for the second case. -/
theorem transGen_extend :
    TransGen (extend R P T B n) x y ↔
      TransGen R x y ∨ (Reach R x P ∧ ∃ t, T t ∧ ReflTransGen R t y) ∨
        ((Reach R x P ∨ Reach R x B) ∧ y = n) := by
  have le : R ≤ extend R P T B n := fun _ _ he => Or.inl he
  constructor
  · intro p
    induction p with
    | single he =>
      rcases he with he | ⟨hp, ht⟩ | ⟨hp, rfl⟩
      · exact Or.inl (.single he)
      · exact Or.inr (Or.inl ⟨Reach.self hp, _, ht, .refl⟩)
      · exact Or.inr (Or.inr ⟨hp.imp Reach.self Reach.self, rfl⟩)
    | tail _ he ih =>
      rcases ih with p | ⟨hp, t, ht, p⟩ | ⟨_, rfl⟩
      · rcases he with he | ⟨hq, ht⟩ | ⟨hq, rfl⟩
        · exact Or.inl (p.tail he)
        · exact Or.inr (Or.inl ⟨⟨_, p.to_reflTransGen, hq⟩, _, ht, .refl⟩)
        · exact Or.inr (Or.inr ⟨reach_or.mp ⟨_, p.to_reflTransGen, hq⟩, rfl⟩)
      · rcases he with he | ⟨_, ht'⟩ | ⟨_, rfl⟩
        · exact Or.inr (Or.inl ⟨hp, t, ht, p.tail he⟩)
        · exact Or.inr (Or.inl ⟨hp, _, ht', .refl⟩)
        · exact Or.inr (Or.inr ⟨Or.inl hp, rfl⟩)
      · exact absurd he (h.out_extend _)
  · rintro (p | ⟨⟨z, p, hp⟩, t, ht, q⟩ | ⟨hp, rfl⟩)
    · exact TransGen.mono le _ _ p
    · exact (TransGen.tail' (ReflTransGen.mono le _ _ p) (Or.inr (Or.inl ⟨hp, ht⟩))).trans_left
        (ReflTransGen.mono le _ _ q)
    · obtain ⟨z, p, he⟩ := reach_or.mpr hp
      exact TransGen.tail' (ReflTransGen.mono le _ _ p) (Or.inr (Or.inr ⟨he, rfl⟩))

/-- In the absence of an old cycle, a cycle exists exactly when an old target reaches
a predecessor. -/
theorem acyclic_extend (hac : Acyclic R) :
    Acyclic (extend R P T B n) ↔ ¬ ∃ t, T t ∧ Reach R t P := by
  constructor
  · rintro hs ⟨t, ht, hr⟩
    exact hs.irrefl t (h.transGen_extend.mpr (Or.inr (Or.inl ⟨hr, t, ht, .refl⟩)))
  · intro hn
    refine acyclic_iff.mpr fun x hx => ?_
    rcases h.transGen_extend.mp hx with p | ⟨hp, t, ht, p⟩ | ⟨_, rfl⟩
    · exact hac.irrefl x p
    · exact hn ⟨t, ht, hp.of_path p⟩
    · obtain ⟨z, hz, _⟩ := TransGen.head'_iff.mp hx
      exact h.out_extend z hz

/-- A path to an old target uses only old edges, or goes from a predecessor to a target. -/
theorem reach_old (hq : ¬ Q n) :
    Reach (extend R P T B n) x Q ↔ Reach R x Q ∨
      (Reach R x P ∧ ∃ t, T t ∧ Reach R t Q) := by
  constructor
  · rintro ⟨y, p, hy⟩
    rcases reflTransGen_iff_eq_or_transGen.mp p with rfl | p
    · exact Or.inl (Reach.self hy)
    rcases h.transGen_extend.mp p with p | ⟨hp, t, ht, p⟩ | ⟨_, rfl⟩
    · exact Or.inl ⟨y, p.to_reflTransGen, hy⟩
    · exact Or.inr ⟨hp, t, ht, y, p, hy⟩
    · exact absurd hy hq
  · rintro (⟨y, p, hy⟩ | ⟨hp, t, ht, y, p, hy⟩)
    · exact ⟨y, ReflTransGen.mono (fun _ _ he => Or.inl he) _ _ p, hy⟩
    · exact ⟨y, (h.transGen_extend.mpr (Or.inr (Or.inl ⟨hp, t, ht, p⟩))).to_reflTransGen, hy⟩

/-- A node reaches some member of `P` after the extension exactly when it did before. -/
theorem reach_pred : Reach (extend R P T B n) x P ↔ Reach R x P := by
  rw [h.reach_old h.pred]
  exact ⟨fun he => he.elim id And.left, Or.inl⟩

/-- Each nonempty path to the new node starts with an old path to either kind of
predecessor. -/
theorem reach_new :
    ReflTransGen (extend R P T B n) x n ↔ x = n ∨ Reach R x P ∨ Reach R x B := by
  rw [reflTransGen_iff_eq_or_transGen, h.transGen_extend]
  constructor
  · rintro (rfl | p | ⟨hp, _⟩ | ⟨he, _⟩)
    · exact Or.inl rfl
    · exact Or.inl (h.old_into p.to_reflTransGen)
    · exact Or.inr (Or.inl hp)
    · exact Or.inr he
  · rintro (rfl | he)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr ⟨he, rfl⟩))

end New

end IsolationMonitoring.SI.Front
