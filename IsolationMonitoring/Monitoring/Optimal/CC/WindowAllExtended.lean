module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllLayerBounds

/-!
# A larger union of limits for CC windows

At `D = min d V`, include all session limits for one key when `V ≤ 32*D`.
Also include `4 ≤ K ≤ S` with `K * min V (K*D) ≤ 96*S` and `12 ≤ K ≤ S`
with both `K*D ≤ 16*S` and `V ≤ 64*K`. Keep all limits in `Covered`.
For `d,V ≥ 2` and positive `K,S` in this union, the window
checker uses at most 450000 times the extended lower bound on `Within d K V S`.
The comparison checkers must monitor CC on all of `Admissible.stale d`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.All

open OnlineChecker

/-- Include `Covered`, one key with `V ≤ 32*D`, `4 ≤ K ≤ S` with
`K * min V (K*D) ≤ 96*S`, or `12 ≤ K ≤ S` with `K*D ≤ 16*S` and `V ≤ 64*K`. -/
def Extended (D K V S : ℕ) : Prop :=
  Covered D K V S ∨ K = 1 ∧ V ≤ 32*D ∨
  4 ≤ K ∧ K ≤ S ∧ K*min V (K*D) ≤ 96*S ∨
  12 ≤ K ∧ K ≤ S ∧ K*D ≤ 16*S ∧ V ≤ 64*K

/-- Decide membership in the extended union at depth `D`. -/
instance (D K V S : ℕ) : Decidable (Extended D K V S) := by
  unfold Extended
  infer_instance

/-- The triples `(S,K,V)` with `1 ≤ S`, `1 ≤ K`, `2 ≤ V` and
`Extended (min d V) K V S`. -/
abbrev ExtendedLimits (d : ℕ) :=
  {p : ℕ × ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 2 ≤ p.2.2 ∧
  Extended (min d p.2.2) p.2.1 p.2.2 p.1}

variable {d K V S : ℕ}

private theorem upper (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : 2 ≤ V)
    (hc : Extended (min d V) K V S) :
    (windowChecker d).UsesBits (Within d K V S) (450000*extendedLower d K V S) := by
  rcases hc with h | ⟨rfl,h⟩ | h
  · let p : Limits d := ⟨(S,K,V),hs,hk,hv,h⟩
    exact ((monitors_tightBits d hd).2.1 p).mono_bits
      (Nat.mul_le_mul_left 450000 (le_max_left _ _))
  · apply usesBits_effective hd hv
    have hu := usesBits_layers (le_min hd hv) (min_le_right _ _) hs h
    simp only [extendedLower,lowerBits,min_eq_left (min_le_right d V)] at hu ⊢
    exact hu.mono_bits (Nat.mul_le_mul_right _ (by decide))
  · apply usesBits_effective hd hv
    by_cases e : K*min V (K*min d V) ≤ 96*S
    · have h₁ : 4 ≤ K ∧ K ≤ S := by omega
      apply (usesBits_partialTags (le_min hd hv) (by omega) h₁.1 h₁.2 e).mono_bits
      apply Nat.mul_le_mul_left
      unfold extendedLower lowerBits
      omega
    obtain ⟨hk',hs',ht,hv'⟩ := h.resolve_left (fun h => e h.2.2)
    have he : 96*S < K*V := lt_of_not_ge fun he =>
      e ((Nat.mul_le_mul_left _ (min_le_left _ _)).trans he)
    apply (usesBits_groups hk' hs' ht hv' he).mono_bits
    apply Nat.mul_le_mul_left
    unfold extendedLower
    omega

/-- For `d ≥ 2`, the window checker monitors CC on all of `Admissible.stale d`.
For positive `S,K`, `V ≥ 2` and `Extended (min d V) K V S`, it uses at most
450000 times `extendedLower d K V S` bits on `Within d K V S`, with additive term
zero. Each checker correct for CC on all of `Admissible.stale d` needs at least
`extendedLower d K V S` bits on this class. -/
theorem monitors_extended (d : ℕ) (hd : 2 ≤ d) :
    (windowChecker d).Monitors .cc (Admissible.stale d) ∧
      (windowChecker d).TightBits .cc (Admissible.stale d)
        (fun p : ExtendedLimits d => Within d p.val.2.1 p.val.2.2 p.val.1)
        (fun p => extendedLower d p.val.2.1 p.val.2.2 p.val.1) 450000 0 := by
  refine ⟨monitors d,fun p => ?_,fun p => ?_⟩
  · obtain ⟨hs,hk,hv,hc⟩ := p.property
    exact upper hd hk hs hv hc
  · obtain ⟨hs,hk,hv,_⟩ := p.property
    exact needsBits_extended hd hk hs hv

/-- For `d,V ≥ 2`, positive `K,S` and `Extended (min d V) K V S`, the window
checker monitors CC on all of `Admissible.stale d` and uses at most 450000 times
the sum of costs on `Within d K V S`. Each checker correct for CC on the full
promise needs at least the sum divided by 242, rounded up, on this class. -/
theorem extendedGrowth_spec (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : 2 ≤ V)
    (hc : Extended (min d V) K V S) :
    (windowChecker d).Monitors .cc (Admissible.stale d) ∧
    (windowChecker d).UsesBits (Within d K V S) (450000 * extendedGrowth d K V S) ∧
    NeedsBits .cc (Admissible.stale d) (Within d K V S)
      ((extendedGrowth d K V S+241)/242) := by
  obtain ⟨h₁,h₂⟩ := extendedGrowth_bounds hd hk hs hv
  refine ⟨monitors d,(upper hd hk hs hv hc).mono_bits
    (Nat.mul_le_mul_left _ h₁),fun C h b hb => ?_⟩
  have h' := needsBits_extended hd hk hs hv C h b hb
  omega

end IsolationMonitoring.Optimal.CC.Window.All
