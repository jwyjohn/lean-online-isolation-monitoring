module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeEstimate

/-!
# Joint bounds for SI with few sessions

For `1 ≤ S ≤ K`, the ratio of the number of keys to the number of sessions has
no upper limit. Use the smaller of the value and staleness limits as the depth.
The code of the reached states has size within a constant factor of the lower
bound if the bits per value are at most a fixed multiple of the sum of the
session limit and the bits for a key and a position in the window.

For `1 ≤ M`, `tightBits_few` includes all `2 ≤ V ≤ d`. The comparison checkers
must be correct for SI on all of `Admissible.updateStale d`. Count their states on
`SI.Within d K V S`. At depth at least three, `tightBits_range` permits all `V ≥ 2`.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open OnlineChecker

/-- For `d,V ≥ 2` and `1 ≤ S ≤ K`, each checker correct for SI on
`Admissible.updateStale d` needs `fewBits (min d V) K S` bits on `SI.Within d K V S`. -/
theorem needsBits_few_min (d K V S : ℕ) (hd : 2 ≤ d) (hv : 2 ≤ V)
    (hs : 1 ≤ S) (hk : S ≤ K) :
    NeedsBits .si (Admissible.updateStale d) (SI.Within d K V S)
      (fewBits (min d V) K S) := by
  intro C hc b hb
  have ha : ∀ l : List (Arrival ℕ ℕ), Admissible.updateStale (min d V) l →
      Admissible.updateStale d l := fun _ h => ⟨h.1, h.2.mono (min_le_left _ _)⟩
  exact needsBits_few _ _ _ _ (le_min hd hv) (min_le_right _ _) hs hk C (hc.mono ha)
    b (hb.mono fun l h => ⟨ha l h.1,h.2⟩)

/-- On the bounded class with `d,V ≥ 2` and `1 ≤ S ≤ K`, a code at the smaller
depth also bounds the number of states reached at depth `d`. -/
theorem usesBits_few_min (d K V S : ℕ) (hd : 2 ≤ d) (hv : 2 ≤ V) (hs : 1 ≤ S) (hk : S ≤ K) :
    (checker ℕ ℕ d).UsesBits (SI.Within d K V S)
      (K * min d V * Nat.clog 2 (V+1) + 1807 * fewBits (min d V) K S) := by
  classical
  rcases le_total d V with h | h
  · rw [min_eq_left h]
    exact usesBits_few d K V S hd hs hk
  rw [min_eq_right h]
  let c := checker ℕ ℕ d
  let rep (s : c.State) :=
    if h : ∃ l, SI.Within d K V S l ∧ c.run l = s then h.choose else []
  have spec (l) (hl : SI.Within d K V S l) :
      SI.Within d K V S (rep (c.run l)) ∧ c.run (rep (c.run l)) = c.run l := by
    unfold rep
    split
    next h => exact h.choose_spec
    next h => exact (h ⟨l,hl,rfl⟩).elim
  obtain ⟨f,hf⟩ := usesBits_few V K V S hv hs hk
  refine ⟨fun s => f ((checker ℕ ℕ V).run (rep s)),fun l r hl hr he => ?_⟩
  obtain ⟨h₁,e₁⟩ := spec l hl
  obtain ⟨h₂,e₂⟩ := spec r hr
  exact e₁.symm.trans ((run_eq_of_value_eq h₁ h₂
    (hf _ _ (within_values h₁) (within_values h₂) he)).trans e₂)

/-- Session, key and value limits. A factor `M` bounds the cost of one value. -/
structure FewLimits (d M : ℕ) where
  /-- Session limit. -/
  S : ℕ
  /-- Key limit. -/
  K : ℕ
  /-- Value limit. -/
  V : ℕ
  /-- At least one session is available. -/
  sessions : 1 ≤ S
  /-- The key limit is at least the session limit. -/
  keys : S ≤ K
  /-- At least two values are available. -/
  values : 2 ≤ V
  /-- Allow a value limit if the bits for one value or an empty cell are at most
  `M` times the sum of the session limit, the bits for the smaller depth and the
  bits for the key limit. At `3 ≤ d`, `tightBits_range` omits this condition. -/
  cost : Nat.clog 2 (V+1) ≤ M * (Nat.clog 2 (min d V + 1) + Nat.clog 2 (K+1) + S)

/-- At depth at least two, for each triple of limits in `FewLimits d M`, the SI
front checker has a code on `SI.Within d K V S` within factor `1807 + 69*M` of
the lower bound for all checkers correct for SI on `Admissible.updateStale d`. -/
theorem tightBits_few (d M : ℕ) (hd : 2 ≤ d) :
    (checker ℕ ℕ d).TightBits .si (Admissible.updateStale d)
      (fun p : FewLimits d M => SI.Within d p.K p.V p.S)
      (fun p => fewBits (min d p.V) p.K p.S) (1807 + 69*M) 0 := by
  refine ⟨fun p => ?_, fun p => needsBits_few_min _ _ _ _ hd p.values p.sessions p.keys⟩
  apply (usesBits_few_min d p.K p.V p.S hd p.values p.sessions p.keys).mono_bits
  have h := Nat.mul_le_mul_left (p.K * min d p.V) p.cost
  rw [Nat.mul_left_comm _ M] at h
  have he := h.trans (Nat.mul_le_mul_left M
    (few_cost (le_min hd p.values) p.sessions p.keys))
  rw [Nat.add_zero,Nat.add_mul,Nat.mul_comm 69,Nat.mul_assoc M,Nat.add_comm]
  exact Nat.add_le_add_left he _

end IsolationMonitoring.SI.Front
