module

public import Cslib.Foundations.Relation.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Lattice
public import Mathlib.Order.PropInstances

/-!
# Relations and acyclicity

This file contains the lemmas about binary relations that the framework uses.
A relation on `α` has the type `α → α → Prop`. The union of two relations `r` and `s` is `r ⊔ s`.

## Main definitions

* `Rel.edge u v`: the relation that contains only the pair `(u, v)`.
* `Rel.Link r p q` holds when a path of length zero or more goes from `p` to `q`.

## Main statements

* `acyclic_iff`: a relation is acyclic if and only if no element reaches itself in one or more
  steps.
* `Acyclic.mono`: a relation that is contained in an acyclic relation is acyclic.
* `transGen_sup_edge`: a path in `r ⊔ Rel.edge u v` is a path in `r`, or it goes to `u` and
  continues from `v`.
* `reflTransGen_sup_edge` also permits a path of length zero.
* `path_into` splits a path when all new edges end at one vertex.
* `transGen_sup_into` describes the paths after adding edges into one new vertex.
* `transGen_eq_of_le` gives equal transitive closures if each relation lies in the
  transitive closure of the other.
* `acyclic_extra` gives a condition for adding edges that cannot occur in sequence.
* `acyclic_sup_edge_iff`: the relation `r ⊔ Rel.edge u v` is acyclic if and only if `r` is
  acyclic and `v` does not reach `u` in `r`. Incremental cycle detection uses this statement:
  a checker must only make one reachability query before it adds an edge.
* `acyclic_sup_edge_of_transGen`: an edge that the transitive closure already contains does not
  change acyclicity.
* `acyclic_sup_of_no_out`: edges into a node `t` keep a relation acyclic, if no edge leaves `t`.
* `acyclic_congr`: two relations with the same transitive closure are acyclic together.

The definition of `Relation.Acyclic` comes from CSLib.
-/

@[expose] public section

namespace IsolationMonitoring

open Relation

variable {α : Type*} {r s : α → α → Prop} {a b u v : α}

/-- The relation that contains only the pair `(u, v)`. -/
def Rel.edge (u v : α) : α → α → Prop := fun a b => a = u ∧ b = v

/-- A path of length zero or more between two sets of vertices. -/
def Rel.Link (r : α → α → Prop) (p q : α → Prop) : Prop :=
  ∃ a b, p a ∧ q b ∧ ReflTransGen r a b

@[simp]
theorem Rel.edge_apply : Rel.edge u v a b ↔ a = u ∧ b = v := Iff.rfl

theorem Rel.edge_self : Rel.edge u v u v := ⟨rfl, rfl⟩

@[simp]
theorem rel_sup_apply : (r ⊔ s) a b ↔ r a b ∨ s a b := Iff.rfl

/-- A relation is acyclic if and only if no element reaches itself in one or more steps. -/
theorem acyclic_iff : Acyclic r ↔ ∀ a, ¬ TransGen r a a :=
  ⟨fun h => h.irrefl, fun h => ⟨h⟩⟩

/-- A relation that is contained in an acyclic relation is acyclic. -/
theorem Acyclic.mono (h : r ≤ s) (hs : Acyclic s) : Acyclic r :=
  acyclic_le h hs

/-- In an acyclic relation, no element is related to itself. -/
theorem Acyclic.irrefl' (h : Acyclic r) (a : α) : ¬ r a a :=
  fun haa => h.irrefl a (TransGen.single haa)

/-- In an acyclic relation, two elements that reach each other are equal. -/
theorem Acyclic.antisymm (h : Acyclic r) (hab : ReflTransGen r a b) (hba : ReflTransGen r b a) :
    a = b := by
  rcases reflTransGen_iff_eq_or_transGen.mp hab with rfl | hab'
  · rfl
  · exact absurd (hab'.trans_left hba) (h.irrefl a)

/-- The transitive closure of an acyclic relation is acyclic. -/
theorem Acyclic.transGen (h : Acyclic r) : Acyclic (TransGen r) := by
  refine acyclic_iff.mpr fun a ha => h.irrefl a ?_
  exact TransGen.closed le_rfl _ _ ha

/--
A path in `r ⊔ Rel.edge u v` from `a` to `b` is a path in `r`,
or it has a part in `r` from `a` to `u` and a part in `r` from `v` to `b`.
-/
theorem transGen_sup_edge (h : TransGen (r ⊔ Rel.edge u v) a b) :
    TransGen r a b ∨ (ReflTransGen r a u ∧ ReflTransGen r v b) := by
  induction h with
  | single hab =>
    rcases hab with hab | ⟨rfl, rfl⟩
    · exact Or.inl (TransGen.single hab)
    · exact Or.inr ⟨ReflTransGen.refl, ReflTransGen.refl⟩
  | tail _ hcb ih =>
    rcases hcb with hcb | ⟨rfl, rfl⟩
    · rcases ih with ih | ⟨h₁, h₂⟩
      · exact Or.inl (ih.tail hcb)
      · exact Or.inr ⟨h₁, h₂.tail hcb⟩
    · rcases ih with ih | ⟨h₁, _⟩
      · exact Or.inr ⟨ih.to_reflTransGen, ReflTransGen.refl⟩
      · exact Or.inr ⟨h₁, ReflTransGen.refl⟩

section

variable {r' : α → α → Prop} {P : α → Prop} {n : α}

/--
Let each new edge go from a node with the property `P` into the node `n`. Let no edge of `r`
leave `n`, and let `n` not have the property `P`. Then a path of the new relation is a path of
`r`, or it is a path of `r` to a node with the property `P` and then one new edge.
-/
theorem transGen_sup_into {a b : α} (hout : ∀ c, ¬ r n c) (hP : ¬ P n) :
    TransGen (r ⊔ fun x y => P x ∧ y = n) a b ↔
      TransGen r a b ∨ ((∃ p, P p ∧ ReflTransGen r a p) ∧ b = n) := by
  constructor
  · intro h
    induction h with
    | single hab =>
      rcases hab with hab | ⟨hp, rfl⟩
      · exact Or.inl (TransGen.single hab)
      · exact Or.inr ⟨⟨_, hp, ReflTransGen.refl⟩, rfl⟩
    | tail _ hcb ih =>
      rcases ih with ih | ⟨-, rfl⟩
      · rcases hcb with hcb | ⟨hp, rfl⟩
        · exact Or.inl (ih.tail hcb)
        · exact Or.inr ⟨⟨_, hp, ih.to_reflTransGen⟩, rfl⟩
      · rcases hcb with hcb | ⟨hp, -⟩
        · exact absurd hcb (hout _)
        · exact absurd hp hP
  · rintro (h | ⟨⟨p, hp, hap⟩, rfl⟩)
    · exact TransGen.mono le_sup_left _ _ h
    · exact TransGen.tail' (ReflTransGen.mono le_sup_left _ _ hap) (Or.inr ⟨hp, rfl⟩)

/-- Two relations have the same transitive closure if each lies in the transitive closure
of the other relation. -/
theorem transGen_eq_of_le (h₁ : r ≤ TransGen r') (h₂ : r' ≤ TransGen r) :
    TransGen r = TransGen r' := by
  have key : ∀ {r r' : α → α → Prop}, r ≤ TransGen r' →
      ∀ a b, TransGen r a b → TransGen r' a b := by
    intro r r' h a b hab
    induction hab with
    | single hab => exact h _ _ hab
    | tail _ hcb ih => exact ih.trans (h _ _ hcb)
  funext a b
  exact propext ⟨key h₁ a b, key h₂ a b⟩

/-- Two relations with the same transitive closure have the same reflexive transitive closure. -/
theorem reflTransGen_eq_of_transGen_eq (h : TransGen r = TransGen r') :
    ReflTransGen r = ReflTransGen r' := by
  funext a b
  rw [reflTransGen_iff_eq_or_transGen, reflTransGen_iff_eq_or_transGen, h]

/-- A path with possible length zero in `r ⊔ Rel.edge u v` is such a path in `r`, or it has a part
in `r` to `u` and a part in `r` from `v`. -/
theorem reflTransGen_sup_edge (h : ReflTransGen (r ⊔ Rel.edge u v) a b) :
    ReflTransGen r a b ∨ (ReflTransGen r a u ∧ ReflTransGen r v b) := by
  rcases reflTransGen_iff_eq_or_transGen.mp h with rfl | h
  · exact Or.inl ReflTransGen.refl
  · exact (transGen_sup_edge h).imp_left TransGen.to_reflTransGen

end

/-- Let all edges of `E` end at `w`. A nonempty path in `R ⊔ E` gives a nonempty path in `R`
or two paths in `R` joined by one edge of `E`. Either of those two paths can have length zero. -/
theorem path_into {R E : α → α → Prop} {u v w : α}
    (he : ∀ a b, E a b → b = w) (h : TransGen (R ⊔ E) u v) :
    TransGen R u v ∨ ∃ t, ReflTransGen R u t ∧ E t w ∧ ReflTransGen R w v := by
  induction h with
  | single h =>
    rcases h with h | h
    · exact Or.inl (.single h)
    · obtain rfl := he _ _ h
      exact Or.inr ⟨_, .refl, h, .refl⟩
  | tail _ h ih =>
    rcases h with h | h
    · rcases ih with h' | ⟨t, hut, ht, h'⟩
      · exact Or.inl (h'.tail h)
      · exact Or.inr ⟨t, hut, ht, h'.tail h⟩
    · obtain rfl := he _ _ h
      rcases ih with h' | ⟨t, hut, ht, _⟩
      · exact Or.inr ⟨_, h'.to_reflTransGen, h, .refl⟩
      · exact Or.inr ⟨t, hut, ht, .refl⟩

/--
**Incremental cycle detection.** The relation `r ⊔ Rel.edge u v` is acyclic if and only if
`r` is acyclic and `v` does not reach `u` in `r`.
-/
theorem acyclic_sup_edge_iff :
    Acyclic (r ⊔ Rel.edge u v) ↔ Acyclic r ∧ ¬ ReflTransGen r v u := by
  constructor
  · intro h
    refine ⟨Acyclic.mono le_sup_left h, fun hvu => h.irrefl u ?_⟩
    exact TransGen.head' (Or.inr Rel.edge_self) (ReflTransGen.mono le_sup_left _ _ hvu)
  · rintro ⟨hr, hvu⟩
    refine acyclic_iff.mpr fun a ha => ?_
    rcases transGen_sup_edge ha with ha | ⟨h₁, h₂⟩
    · exact hr.irrefl a ha
    · exact hvu (h₂.trans h₁)

/-- If `r` is acyclic and `v` does not reach `u`, then the edge `(u, v)` can be added. -/
theorem Acyclic.sup_edge (hr : Acyclic r) (hvu : ¬ ReflTransGen r v u) :
    Acyclic (r ⊔ Rel.edge u v) :=
  acyclic_sup_edge_iff.mpr ⟨hr, hvu⟩

/-- If `v` reaches `u` in `r`, then the edge `(u, v)` closes a cycle. -/
theorem not_acyclic_sup_edge (hvu : ReflTransGen r v u) : ¬ Acyclic (r ⊔ Rel.edge u v) :=
  fun h => (acyclic_sup_edge_iff.mp h).2 hvu

/-- An edge that the transitive closure already contains does not change acyclicity. -/
theorem acyclic_sup_edge_of_transGen (huv : TransGen r u v) :
    Acyclic (r ⊔ Rel.edge u v) ↔ Acyclic r := by
  refine ⟨fun h => Acyclic.mono le_sup_left h, fun hr => Acyclic.sup_edge hr fun hvu => ?_⟩
  exact hr.irrefl u (huv.trans_left hvu)

section Union

variable {r₁ r₂ : α → α → Prop} {t : α}

/--
Let each edge of `r₂` go into `t`. Let no edge of `r₁` and no edge of `r₂` leave `t`. Then the
relation `r₁ ⊔ r₂` is acyclic if `r₁` is acyclic.
-/
theorem acyclic_sup_of_no_out (h₁ : Acyclic r₁) (hin : ∀ a b, r₂ a b → b = t)
    (hout₁ : ∀ b, ¬ r₁ t b) (hout₂ : ∀ b, ¬ r₂ t b) : Acyclic (r₁ ⊔ r₂) := by
  have hout : ∀ b, ¬ (r₁ ⊔ r₂) t b := fun b h => h.elim (hout₁ b) (hout₂ b)
  have key : ∀ a b, TransGen (r₁ ⊔ r₂) a b → b ≠ t → TransGen r₁ a b := by
    intro a b h
    induction h with
    | single hab => exact fun hb => TransGen.single (hab.resolve_right fun h => hb (hin _ _ h))
    | tail _ hcb ih =>
      intro hb
      exact (ih fun hc => hout _ (hc ▸ hcb)).tail (hcb.resolve_right fun h => hb (hin _ _ h))
  refine acyclic_iff.mpr fun a ha => ?_
  by_cases hat : a = t
  · obtain ⟨c, hc, -⟩ := TransGen.head'_iff.mp ha
    exact hout c (hat ▸ hc)
  · exact h₁.irrefl a (key a a ha hat)

/-- Two relations with the same transitive closure are acyclic together. -/
theorem acyclic_congr (h : TransGen r₁ = TransGen r₂) : Acyclic r₁ ↔ Acyclic r₂ := by
  rw [acyclic_iff, acyclic_iff, h]

end Union

/-- Each base edge follows the order, also when one extra edge follows it.
Two extra edges cannot occur in sequence. Thus the union has no cycle. -/
theorem acyclic_extra {τ : Type*} {co base extra : τ → τ → Prop} [IsStrictTotalOrder τ co]
    (hb : base ≤ co) (hp : ∀ x y z, base x y → extra y z → co x z)
    (hn : ∀ x y z, extra x y → ¬ extra y z) : Acyclic (base ⊔ extra) := by
  have path : ∀ x y z, base x y → ReflTransGen (base ⊔ extra) y z →
      co x z ∧ ∀ w, extra z w → co x w := by
    intro x y z hxy hyz
    induction hyz with
    | refl => exact ⟨hb _ _ hxy, fun w => hp _ _ w hxy⟩
    | tail _ huv ih =>
      rcases huv with h | h
      · exact ⟨IsTrans.trans _ _ _ ih.1 (hb _ _ h),
          fun w hw => IsTrans.trans _ _ _ ih.1 (hp _ _ _ h hw)⟩
      · exact ⟨ih.2 _ h, fun w hw => absurd hw (hn _ _ w h)⟩
  refine acyclic_iff.mpr fun x hx => ?_
  obtain ⟨y, hxy, hyx⟩ := TransGen.head'_iff.mp hx
  rcases hxy with h | h
  · exact Std.Irrefl.irrefl x (path x y x h hyx).1
  rcases reflTransGen_iff_eq_or_transGen.mp hyx with rfl | h'
  · exact hn _ _ _ h h
  obtain ⟨z, hyz, hzx⟩ := TransGen.head'_iff.mp h'
  exact Std.Irrefl.irrefl y ((path y z x (hyz.resolve_right (hn _ _ _ h)) hzx).2 y h)

open Relation

variable {α : Type*} {R : α → α → Prop} {Q : α → Prop} {x y : α}

/-! ### Reachability into a set -/

/-- There is a path of length zero or more from `x` to a node in `Q`. -/
def Reach (R : α → α → Prop) (x : α) (Q : α → Prop) : Prop :=
  ∃ y, ReflTransGen R x y ∧ Q y

/-- A node in the target set reaches that set by a path of length zero. -/
theorem Reach.self (h : Q x) : Reach R x Q := ⟨x, .refl, h⟩

/-- A path to a node that reaches the target set also leads to that set. -/
theorem Reach.of_path (h : Reach R y Q) (p : ReflTransGen R x y) : Reach R x Q := by
  obtain ⟨z, hz, hq⟩ := h
  exact ⟨z, p.trans hz, hq⟩

/-- A node reaches a union exactly when it reaches at least one of the two sets. -/
theorem Reach.or {Q' : α → Prop} : Reach R x (fun y => Q y ∨ Q' y) ↔
    Reach R x Q ∨ Reach R x Q' := by
  simp only [Reach, and_or_left, exists_or]

/-- A path to a singleton ends at its only member. -/
theorem Reach.single : Reach R x (fun u => u = y) ↔ ReflTransGen R x y := by simp [Reach]

namespace SI.Front

/-- Alias of `IsolationMonitoring.Reach`. -/
abbrev Reach (R : α → α → Prop) (x : α) (Q : α → Prop) : Prop :=
  IsolationMonitoring.Reach R x Q

/-- Alias of `IsolationMonitoring.Reach.self`. -/
alias Reach.self := IsolationMonitoring.Reach.self

/-- Alias of `IsolationMonitoring.Reach.of_path`. -/
alias Reach.of_path := IsolationMonitoring.Reach.of_path

/-- Alias of `IsolationMonitoring.Reach.or`. -/
alias reach_or := IsolationMonitoring.Reach.or

/-- Alias of `IsolationMonitoring.Reach.single`. -/
alias reach_single := IsolationMonitoring.Reach.single

end SI.Front

end IsolationMonitoring
