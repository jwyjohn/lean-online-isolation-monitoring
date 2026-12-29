module

public import IsolationMonitoring.Foundations.Rel

/-!
# Paths after the addition of one vertex

`Extension` relates two graphs that differ only at one vertex. `Extension.acyclic_iff`
gives the cycle test. `Extension.link_iff` gives the paths between two sets of vertices
when the new vertex can join either set.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER

open Relation

variable {α : Type*} {r s : α → α → Prop} {n a b : α} {p q : α → Prop}

/-- A path of length zero or more between two sets of vertices. -/
def Link (r : α → α → Prop) (p q : α → Prop) : Prop :=
  ∃ a b, p a ∧ q b ∧ ReflTransGen r a b

/-- The graph `s` adds edges at `n` to the graph `r`. -/
structure Extension (r s : α → α → Prop) (n : α) : Prop where
  mono : r ≤ s
  old : ∀ {x y}, x ≠ n → y ≠ n → s x y → r x y
  loop : ¬ s n n

namespace Extension

variable (e : Extension r s n)
include e

/-- A path either uses old edges or has an initial and a final part at the new vertex. -/
theorem split (h : TransGen s a b) :
    TransGen r a b ∨
    (a = n ∨ ∃ x, ReflTransGen r a x ∧ s x n) ∧
    (b = n ∨ ∃ y, s n y ∧ ReflTransGen r y b) := by
  induction h with
  | @single b h =>
    by_cases ha : a = n
    · exact .inr ⟨.inl ha, .inr ⟨_, ha ▸ h, .refl⟩⟩
    by_cases hb : b = n
    · exact .inr ⟨.inr ⟨_, .refl, hb ▸ h⟩, .inl hb⟩
    exact .inl (.single (e.old ha hb h))
  | @tail c b _ h ih =>
    by_cases hc : c = n
    · subst c
      refine .inr ⟨?_, .inr ⟨_, h, .refl⟩⟩
      rcases ih with ho | ⟨hi, -⟩
      · obtain ⟨x, hx, hx'⟩ := TransGen.tail'_iff.mp ho
        exact .inr ⟨x, hx, e.mono _ _ hx'⟩
      exact hi
    by_cases hb : b = n
    · subst b
      refine .inr ⟨?_, .inl rfl⟩
      exact ih.elim (fun ho => .inr ⟨_, ho.to_reflTransGen, h⟩) And.left
    have h' := e.old hc hb h
    rcases ih with ho | ⟨hi, he | ⟨y, hy, hy'⟩⟩
    · exact .inl (ho.tail h')
    · exact absurd he hc
    · exact .inr ⟨hi, .inr ⟨y, hy, hy'.tail h'⟩⟩

/-- For an acyclic old graph, a cycle exists exactly when an outgoing edge leads back to an
incoming edge in the old graph. -/
theorem acyclic_iff (hr : Acyclic r) :
    Acyclic s ↔ ¬ Link r (s n) (fun x => s x n) := by
  constructor
  · rintro hs ⟨a, b, ha, hb, h⟩
    exact hs.irrefl n ((TransGen.head' ha (ReflTransGen.mono e.mono _ _ h)).tail hb)
  · intro hn
    refine IsolationMonitoring.acyclic_iff.mpr fun x h => ?_
    by_cases hx : x = n
    · subst x
      obtain ⟨y, hy, hy'⟩ := TransGen.head'_iff.mp h
      have hne : y ≠ n := fun h => e.loop (h ▸ hy)
      rcases reflTransGen_iff_eq_or_transGen.mp hy' with he | ht
      · exact hne he.symm
      rcases e.split ht with ho | ⟨hi, -⟩
      · obtain ⟨z, hz, hz'⟩ := TransGen.tail'_iff.mp ho
        exact hn ⟨y, z, hy, e.mono _ _ hz', hz⟩
      obtain ⟨z, hz, hz'⟩ := hi.resolve_left hne
      exact hn ⟨y, z, hy, hz', hz⟩
    rcases e.split h with ho | ⟨hi, hf⟩
    · exact hr.irrefl x ho
    obtain ⟨u, hu, hu'⟩ := hi.resolve_left hx
    obtain ⟨v, hv, hv'⟩ := hf.resolve_left hx
    exact hn ⟨v, u, hv, hu', hv'.trans hu⟩

/-- A path between ports is old or passes through the new vertex. The new vertex can be
an endpoint. The condition `K` removes the entire second port when it ceases to be active. -/
theorem link_iff {p' q' : α → Prop} {P Q K : Prop}
    (hp : ∀ x, p' x ↔ p x ∨ x = n ∧ P) (hq : ∀ x, q' x ↔ K ∧ (q x ∨ x = n ∧ Q))
    (hpn : ¬ p n) (hqn : ¬ q n) :
    Link s p' q' ↔ K ∧ (Link r p q ∨
      (P ∨ Link r p (fun x => s x n)) ∧ (Q ∨ Link r (s n) q)) := by
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    obtain ⟨hk, hy⟩ := (hq y).mp hy
    have hx' := (hp x).mp hx
    refine ⟨hk, ?_⟩
    rcases reflTransGen_iff_eq_or_transGen.mp h with he | ht
    · subst y
      by_cases he : x = n
      · subst x
        exact .inr ⟨.inl (hx'.resolve_left hpn).2, .inl (hy.resolve_left hqn).2⟩
      exact .inl ⟨x, x, hx'.resolve_right (he ∘ And.left),
        hy.resolve_right (he ∘ And.left), .refl⟩
    have hs : (x = n ∨ ∃ u, ReflTransGen r x u ∧ s u n) ∧
        (y = n ∨ ∃ v, s n v ∧ ReflTransGen r v y) ∨ Link r p q := by
      rcases e.split ht with ho | hs
      · rcases hx' with h₁ | ⟨rfl, -⟩
        · rcases hy with h₂ | ⟨rfl, -⟩
          · exact .inr ⟨_, _, h₁, h₂, ho.to_reflTransGen⟩
          obtain ⟨u, hu, hu'⟩ := TransGen.tail'_iff.mp ho
          exact .inl ⟨.inr ⟨u, hu, e.mono _ _ hu'⟩, .inl rfl⟩
        obtain ⟨v, hv, hv'⟩ := TransGen.head'_iff.mp ho
        exact .inl ⟨.inl rfl, .inr ⟨v, e.mono _ _ hv, hv'⟩⟩
      exact .inl hs
    rcases hs with ⟨hi, hf⟩ | ho
    · right
      constructor
      · rcases hx' with h₁ | ⟨-, hP⟩
        · obtain ⟨u, hu, hu'⟩ := hi.resolve_left fun he => hpn (he ▸ h₁)
          exact .inr ⟨x, u, h₁, hu', hu⟩
        exact .inl hP
      · rcases hy with h₂ | ⟨-, hQ⟩
        · obtain ⟨v, hv, hv'⟩ := hf.resolve_left fun he => hqn (he ▸ h₂)
          exact .inr ⟨v, y, hv, h₂, hv'⟩
        exact .inl hQ
    exact .inl ho
  · rintro ⟨hk, ⟨x, y, hx, hy, h⟩ | ⟨hi, hf⟩⟩
    · exact ⟨x, y, (hp x).mpr (.inl hx), (hq y).mpr ⟨hk, .inl hy⟩,
        ReflTransGen.mono e.mono _ _ h⟩
    obtain ⟨x, hx, hx'⟩ : ∃ x, p' x ∧ ReflTransGen s x n := by
      rcases hi with hP | ⟨x, u, hx, hu, h⟩
      · exact ⟨n, (hp n).mpr (.inr ⟨rfl, hP⟩), .refl⟩
      exact ⟨x, (hp x).mpr (.inl hx), (ReflTransGen.mono e.mono _ _ h).tail hu⟩
    rcases hf with hQ | ⟨v, y, hv, hy, h⟩
    · exact ⟨x, n, hx, (hq n).mpr ⟨hk, .inr ⟨rfl, hQ⟩⟩, hx'⟩
    exact ⟨x, y, hx, (hq y).mpr ⟨hk, .inl hy⟩,
      hx'.trans (.head hv (ReflTransGen.mono e.mono _ _ h))⟩

end Extension

end IsolationMonitoring.Optimal.SER
