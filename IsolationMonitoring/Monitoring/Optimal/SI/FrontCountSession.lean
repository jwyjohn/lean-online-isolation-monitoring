module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountGraph

/-!
# A code for the sources of one session

For each source that reaches the session, find its last witness. Theorem `first_last`
selects the earliest such position and resolves ties by rank. `SessionCode.first`
records the source, the key and the keys at later positions.

The chosen position gives a weak cut in the order of its key. Each later witness gives
a strict cut in the order of its own key. All these cuts use the same source.
`session_code` proves that their union gives exactly the sources that reach the session.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Optimal

variable {d K V S s n : ℕ} {l : List (Arrival ℕ ℕ)} {x : Source d K}

/-- The last position of a witness for a source in the session. -/
def LastVisit (l : List (Arrival ℕ ℕ)) (s : ℕ) (x : Source d K) (n : ℕ) : Prop :=
  (∃ p, Visit l s x p ∧ position p = n) ∧ ∀ p, Visit l s x p → position p ≤ n

/-- In a differentiated history with bounded names, each source that reaches a session
has a last witness in that session. -/
theorem Seen.lastVisit (hd : (ofTrace l).Differentiated) (hn : NamesBelow S K V l)
    (h : Seen l s x) : ∃ n, LastVisit l s x n := by
  classical
  let f := (((ofTrace l).ids.toFinset ×ˢ Finset.univ).filter (Visit l s x))
  have mem (p) : p ∈ f ↔ Visit l s x p := by
    refine ⟨fun hp => (Finset.mem_filter.mp hp).2, fun hp => ?_⟩
    obtain ⟨w, hw, hx⟩ := hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨List.mem_toFinset.mpr (mem_ids.mpr hw.group.1), Finset.mem_univ _⟩, w, hw, hx⟩
  obtain ⟨p, hp⟩ := h.visit hd hn
  obtain ⟨q, hq, hm⟩ := f.exists_max_image position ⟨p, (mem p).mpr hp⟩
  exact ⟨_, ⟨q, (mem q).mp hq, rfl⟩, fun t ht => hm t ((mem t).mpr ht)⟩

/-- The source and key at the first last witness, and the set of keys after it.
Use `none` for a session that receives no source. -/
abbrev SessionCode (d K : ℕ) := Option (Source d K × Fin K × (Fin K → Bool))

/-- Record source `x`, the key at `p` and every key with a later `Touch` in session `s`. -/
noncomputable def SessionCode.first (l : List (Arrival ℕ ℕ)) (s : ℕ) (x : Source d K)
    (p : TxnId × Fin K) : SessionCode d K := by
  classical
  exact some (x, p.2, fun u => decide (∃ q w, Touch l s q w ∧ position p < position q ∧ q.2 = u))

/-- The union of the cuts in the orders of the sources. -/
def receives (r : Fin K → Source d K → ℕ) (c : SessionCode d K) (y : Source d K) : Prop :=
  match c with
  | none => False
  | some (x, k, m) => r k y ≤ r k x ∨ ∃ u, m u = true ∧ r u y < r u x

/-- Assume some source has a last witness. Select the earliest such position.
Among the sources with this last position, take one of greatest rank on its key. -/
theorem first_last (h : ∃ n, ∃ x : Source d K, LastVisit l s x n) :
    ∃ (x : Source d K) (p : TxnId × Fin K), Visit l s x p ∧ LastVisit l s x (position p) ∧
      (∀ (y : Source d K) (m : ℕ), LastVisit l s y m → position p ≤ m) ∧
      ∀ y : Source d K, LastVisit l s y (position p) →
        sourceRank l p.2 y ≤ sourceRank l p.2 x := by
  classical
  let n := Nat.find h
  obtain ⟨z, hz⟩ : ∃ z : Source d K, LastVisit l s z n := Nat.find_spec h
  obtain ⟨q, _, hq⟩ := hz.1
  let f := Finset.univ.filter (fun y : Source d K => LastVisit l s y n)
  have mem (y) : y ∈ f ↔ LastVisit l s y n := by simp [f]
  obtain ⟨x, hx, hm⟩ := f.exists_max_image (sourceRank l q.2) ⟨z, (mem z).mpr hz⟩
  have hl := (mem x).mp hx
  obtain ⟨p, hp, he⟩ := hl.1
  refine ⟨x, p, hp, ?_⟩
  rw [he, key_of_position_eq (he.trans hq.symm)]
  exact ⟨hl, fun y _ hy => Nat.find_min' h ⟨y, hy⟩, fun y hy => hm y ((mem y).mpr hy)⟩

/-- One source, one key and a set of keys suffice for all sources of a session when
the history is differentiated, its names are bounded and the writers form chains. -/
theorem session_code (hd : (ofTrace l).Differentiated) (hc : Chains l)
    (hn : NamesBelow S K V l) (s : ℕ) :
    ∃ c : SessionCode d K, ∀ y, receives (sourceRank l) c y ↔ Seen l s y := by
  by_cases h : ∃ y : Source d K, Seen l s y
  case neg => exact ⟨none, fun y => iff_of_false id (fun hy => h ⟨y, hy⟩)⟩
  obtain ⟨z, hz⟩ := h
  obtain ⟨n, hm⟩ := hz.lastVisit hd hn
  obtain ⟨x, p, hp, hl, hmin, hmax⟩ := first_last ⟨n, z, hm⟩
  refine ⟨SessionCode.first l s x p, fun y => ?_⟩
  simp only [SessionCode.first, receives, decide_eq_true_eq]
  constructor
  · rintro (hle | ⟨u, ⟨q, w, hq, he, rfl⟩, hlt⟩)
    · obtain ⟨w, hw, hx⟩ := hp
      exact Visit.seen (p := p) ⟨w, hw, feeds_of_rank_le hd hc hw.writes hx hle⟩
    · have hx : ¬ Feeds l x w := fun h => he.not_ge (hl.2 q ⟨w, hq, h⟩)
      exact Visit.seen (p := q) ⟨w, hq, (hp.later hd hc hq he hx).mpr hlt⟩
  · intro hy
    obtain ⟨m, hm⟩ := hy.lastVisit hd hn
    rcases lt_or_eq_of_le (hmin y m hm) with hlt | he
    · obtain ⟨q, ⟨w, hq, hf⟩, rfl⟩ := hm.1
      have hx : ¬ Feeds l x w := fun h => hlt.not_ge (hl.2 q ⟨w, hq, h⟩)
      exact .inr ⟨q.2, ⟨q, w, hq, hlt, rfl⟩, (hp.later hd hc hq hlt hx).mp hf⟩
    · exact .inl (hmax y (he.symm ▸ hm))

end IsolationMonitoring.SI.Front
