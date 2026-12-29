module

public import IsolationMonitoring.Foundations.Rel

/-!
# Paths after one arrival in the SI graph

`Change` adds every edge from `P` to `Q` and an edge from each vertex in `I` to
the new sink. The set `I` contains `P`. Thus each path to the sink can use just
one new edge. `Change.acyclic_iff` gives the cycle test. `Change.link_iff` gives
the update of the paths between sets of vertices.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SI.Many

open Relation

variable {α : Type*} {r s : α → α → Prop} {P Q I X Y : α → Prop} {n a b : α}

/-- A path of length zero or more between the two sets. -/
def Link (r : α → α → Prop) (X Y : α → Prop) : Prop :=
  ∃ a b, X a ∧ Y b ∧ ReflTransGen r a b

/-- Add all edges from `P` to `Q` and from `I` to the new sink `n`.
Some edges from `P` to `Q` can already belong to `r`. -/
structure Change (r s : α → α → Prop) (P Q I : α → Prop) (n : α) : Prop where
  edge : ∀ x y, s x y ↔ r x y ∨ P x ∧ Q y ∨ I x ∧ y = n
  sub : ∀ x, P x → I x
  sink : ∀ y, ¬ s n y
  fresh : ∀ x, ¬ r x n
  old : ¬ Q n

namespace Change

variable (h : Change r s P Q I n)
include h

theorem mono : r ≤ s := fun x y e => (h.edge x y).mpr (.inl e)

theorem into {x : α} (hx : I x) : s x n := (h.edge x n).mpr (.inr (.inr ⟨hx, rfl⟩))

theorem cross {x y : α} (hx : P x) (hy : Q y) : s x y :=
  (h.edge x y).mpr (.inr (.inl ⟨hx, hy⟩))

/-- One new edge suffices to connect the endpoints of a path that uses new edges. -/
theorem split (e : TransGen s a b) :
    TransGen r a b ∨
      (∃ u, P u ∧ ReflTransGen r a u) ∧ (∃ v, Q v ∧ ReflTransGen r v b) ∨
      (∃ u, I u ∧ ReflTransGen r a u) ∧ b = n := by
  induction e with
  | single e =>
    rcases (h.edge _ _).mp e with e | ⟨hp, hq⟩ | ⟨hi, rfl⟩
    · exact .inl (.single e)
    · exact .inr (.inl ⟨⟨_, hp, .refl⟩, ⟨_, hq, .refl⟩⟩)
    · exact .inr (.inr ⟨⟨_, hi, .refl⟩, rfl⟩)
  | tail _ e ih =>
    rcases ih with ho | ⟨⟨u, hu, hau⟩, v, hv, hvc⟩ | ⟨_, rfl⟩
    · rcases (h.edge _ _).mp e with e | ⟨hp, hq⟩ | ⟨hi, rfl⟩
      · exact .inl (ho.tail e)
      · exact .inr (.inl ⟨⟨_, hp, ho.to_reflTransGen⟩, ⟨_, hq, .refl⟩⟩)
      · exact .inr (.inr ⟨⟨_, hi, ho.to_reflTransGen⟩, rfl⟩)
    · rcases (h.edge _ _).mp e with e | ⟨_, hq⟩ | ⟨_, rfl⟩
      · exact .inr (.inl ⟨⟨_, hu, hau⟩, v, hv, hvc.tail e⟩)
      · exact .inr (.inl ⟨⟨_, hu, hau⟩, _, hq, .refl⟩)
      · exact .inr (.inr ⟨⟨_, h.sub _ hu, hau⟩, rfl⟩)
    · exact absurd e (h.sink _)

/-- If `r` is acyclic, `s` is acyclic exactly when no path in `r` goes from `Q` to `P`.
This includes paths of length zero. -/
theorem acyclic_iff (hr : Acyclic r) : Acyclic s ↔ ¬ Link r Q P := by
  constructor
  · rintro hs ⟨v, u, hv, hu, e⟩
    exact hs.irrefl u (.head' (h.cross hu hv) (ReflTransGen.mono h.mono _ _ e))
  · intro hn
    refine IsolationMonitoring.acyclic_iff.mpr fun x e => ?_
    rcases h.split e with ho | ⟨⟨u, hu, hxu⟩, v, hv, hvx⟩ | ⟨_, rfl⟩
    · exact hr.irrefl x ho
    · exact hn ⟨v, u, hv, hu, hvx.trans hxu⟩
    · obtain ⟨y, hy, -⟩ := TransGen.head'_iff.mp e
      exact h.sink y hy

/-- Only an empty old path can end at the new vertex. -/
theorem eq_of_end (e : ReflTransGen r a n) : n = a := by
  rcases e.cases_tail with he | ⟨x, -, hx⟩
  · exact he
  · exact absurd hx (h.fresh x)

/-- A row can gain the sink. A column can gain the parents, the sink, or both.
If `K` fails, the column disappears. -/
theorem link_iff {X' Y' : α → Prop} {T G J K : Prop}
    (hx : ∀ x, X' x ↔ X x ∨ x = n ∧ T)
    (hy : ∀ y, Y' y ↔ K ∧ (Y y ∨ P y ∧ G ∨ y = n ∧ J))
    (hxn : ¬ X n) (hyn : ¬ Y n) :
    Link s X' Y' ↔ K ∧ ((Link r X Y ∨ Link r X P ∧ (Link r Q Y ∨ G)) ∨
      (T ∨ Link r X I) ∧ J) := by
  have hpn : ¬ P n := fun hp => h.sink n (h.into (h.sub n hp))
  constructor
  · rintro ⟨x, y, hx', hy', e⟩
    obtain ⟨hk, hy'⟩ := (hy y).mp hy'
    have hx' := (hx x).mp hx'
    refine ⟨hk, ?_⟩
    by_cases hye : y = n
    · subst y
      refine .inr ⟨?_, ((hy'.resolve_left hyn).resolve_left (hpn ∘ And.left)).2⟩
      rcases hx' with hx' | ⟨-, ht⟩
      · right
        rcases reflTransGen_iff_eq_or_transGen.mp e with he | ht
        · exact absurd (he.symm ▸ hx') hxn
        rcases h.split ht with ho | ⟨_, v, hv, hvn⟩ | ⟨⟨u, hu, hxu⟩, _⟩
        · obtain ⟨u, -, hu⟩ := TransGen.tail'_iff.mp ho
          exact absurd hu (h.fresh u)
        · exact absurd ((h.eq_of_end hvn).symm ▸ hv) h.old
        · exact ⟨x, u, hx', hu, hxu⟩
      · exact .inl ht
    have hxe : x ≠ n := by
      rintro rfl
      rcases reflTransGen_iff_eq_or_transGen.mp e with he | ht
      · exact hye he
      obtain ⟨v, hv, -⟩ := TransGen.head'_iff.mp ht
      exact h.sink v hv
    have ha := hx'.resolve_right (hxe ∘ And.left)
    left
    have old (ho : ReflTransGen r x y) :
        Link r X Y ∨ Link r X P ∧ (Link r Q Y ∨ G) := by
      rcases hy' with hy' | ⟨hp, hg⟩ | ⟨he, _⟩
      · exact .inl ⟨x, y, ha, hy', ho⟩
      · exact .inr ⟨⟨x, y, ha, hp, ho⟩, .inr hg⟩
      · exact absurd he hye
    rcases reflTransGen_iff_eq_or_transGen.mp e with rfl | ht
    · exact old .refl
    rcases h.split ht with ho | ⟨⟨u, hu, hxu⟩, v, hv, hvy⟩ | ⟨_, he⟩
    · exact old ho.to_reflTransGen
    · refine .inr ⟨⟨x, u, ha, hu, hxu⟩, ?_⟩
      rcases hy' with hy' | ⟨_, hg⟩ | ⟨he, _⟩
      · exact .inl ⟨v, y, hv, hy', hvy⟩
      · exact .inr hg
      · exact absurd he hye
    · exact absurd he hye
  · rintro ⟨hk, (⟨x, y, ha, hb, e⟩ | ⟨⟨x, u, ha, hu, e⟩, hg⟩) | ⟨ht, hj⟩⟩
    · exact ⟨x, y, (hx x).mpr (.inl ha), (hy y).mpr ⟨hk, .inl hb⟩,
        ReflTransGen.mono h.mono _ _ e⟩
    · have hx' := (hx x).mpr (.inl ha)
      have e' := ReflTransGen.mono h.mono _ _ e
      rcases hg with ⟨v, y, hv, hb, f⟩ | hg
      · exact ⟨x, y, hx', (hy y).mpr ⟨hk, .inl hb⟩,
          (e'.tail (h.cross hu hv)).trans (ReflTransGen.mono h.mono _ _ f)⟩
      · exact ⟨x, u, hx', (hy u).mpr ⟨hk, .inr (.inl ⟨hu, hg⟩)⟩, e'⟩
    · have hy' := (hy n).mpr ⟨hk, .inr (.inr ⟨rfl, hj⟩)⟩
      rcases ht with ht | ⟨x, u, ha, hu, e⟩
      · exact ⟨n, n, (hx n).mpr (.inr ⟨rfl, ht⟩), hy', .refl⟩
      · exact ⟨x, n, (hx x).mpr (.inl ha), hy',
          (ReflTransGen.mono h.mono _ _ e).tail (h.into hu)⟩

end Change

end IsolationMonitoring.Optimal.SI.Many
