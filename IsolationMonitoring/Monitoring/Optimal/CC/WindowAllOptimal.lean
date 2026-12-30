module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllExtras

/-!
# One comparison for several ranges of CC windows

For `d,V ≥ 2` and positive `K,S`, put `D = min d V`. The predicate `Covered`
includes all session limits for `2 ≤ K` when `V ≤ 32*D` or `K ≤ 32`.
For `S ≤ 2*K` it includes `V ≤ 3*K*D`. It also includes ranges for many
sessions, few sessions and long names.

On this union, `monitors_tightBits` gives factor 450000 and additive term zero
for the window checker. It counts states on `Within d K V S`. The comparison
checkers must be correct for CC on all of `Admissible.stale d`.
`growth_spec` gives bounds in terms of the sum of costs.
`tightBits_scale` covers every fixed limit on the ratio of `V` to `K*D`
when `S ≤ 2*K`. Its factor is the larger of 450000 and 115000 times that limit.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.All

open OnlineChecker Few

/-- At effective depth `D`, take the union of the following ranges.
* For `S ≤ K`, allow `S ≤ 50`.
* Allow `K*S ≤ Nat.clog 2 (V+1)`.
* For `3 ≤ K`, allow at least twice the number of writers for value tags.
* For `2 ≤ K`, allow `K ≤ 32` or `V ≤ 32*D`.
* For `2 ≤ K` and `S ≤ 2*K`, allow `V ≤ 3*K*D` or `V ≤ 2*D*S`.
* For `K = 1`, allow `D ≤ 32`, or both `D*V ≤ 32*(S-1)*Nat.log 2 D`
  and `Nat.clog 2 (V+1) ≤ 32*Nat.log 2 D`. -/
def Covered (D K V S : ℕ) : Prop :=
  (S ≤ K ∧ S ≤ 50) ∨ K*S ≤ Nat.clog 2 (V+1) ∨
  (3 ≤ K ∧ 2*valueWriters D K V ≤ S) ∨
  (2 ≤ K ∧ (K ≤ 32 ∨ V ≤ 32*D)) ∨
  (2 ≤ K ∧ S ≤ 2*K ∧ (V ≤ 3*K*D ∨ V ≤ 2*D*S)) ∨
  (K = 1 ∧ (D ≤ 32 ∨ D*V ≤ 32*(S-1)*Nat.log 2 D ∧ Nat.clog 2 (V+1) ≤ 32*Nat.log 2 D))

/-- Decide membership in the union by the inequalities on the four parameters. -/
instance (D K V S : ℕ) : Decidable (Covered D K V S) := by
  unfold Covered
  infer_instance

/-- The triples `(S,K,V)` with positive session and key limits, at least two
values and `Covered` at the effective depth. -/
abbrev Limits (d : ℕ) := {p : ℕ × ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 2 ≤ p.2.2 ∧
  Covered (min d p.2.2) p.2.1 p.2.2 p.1}

variable {d K V S : ℕ}

private theorem upper (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : d ≤ V)
    (hc : Covered d K V S) :
    (windowChecker d).UsesBits (Within d K V S) (450000*lowerAt d K V S) := by
  rcases hc with ⟨h,h₁⟩ | h | ⟨h,h'⟩ | ⟨h,h₁⟩ | ⟨h,h₁,h₂⟩ | ⟨h,h₁⟩
  · apply (usesBits_range d K V S hd hv hs h).mono_bits
    rw [lowerAt,min_eq_left h]
    exact Nat.mul_le_mul (by omega) (le_max_left _ _)
  · exact (usesBits_long hd hv hk hs h).mono_bits (Nat.mul_le_mul_right _ (by decide))
  · apply (tightBits_values d K V S hd h hv h').1.mono_bits
    rw [lowerAt,tagBound,ite_eq_left ⟨h,h'⟩]
    omega
  · exact usesBits_bands hd hv h hs h₁
  · by_cases hk' : K ≤ 32
    · exact usesBits_bands hd hv h hs (.inl hk')
    by_cases hs' : S = 1
    · apply (usesBits_range d K V S hd hv hs (by omega)).mono_bits
      rw [lowerAt,min_eq_left (by omega : S ≤ K)]
      exact Nat.mul_le_mul (by omega) (le_max_left _ _)
    by_cases e : V ≤ 2*d*S
    · exact usesBits_rounds hd hv (by omega) (by omega) h₁ e
    have he : d*S ≤ V := by rw [Nat.mul_assoc] at e; omega
    by_cases hV : V ≤ 2*K*d
    · exact usesBits_targets hd (by omega) (by omega) he hV
    have hv' : K*d ≤ V := by rw [Nat.mul_assoc] at hV; omega
    exact (usesBits_scaled (by decide : 1 ≤ 3) hd (by omega) (by omega) h₁ he hv'
      (h₂.resolve_right e)).mono_bits (Nat.mul_le_mul_right _ (by decide))
  · subst K
    exact (usesBits_single hd hv hs h₁).mono_bits (Nat.mul_le_mul_right _ (by decide))

/-- For `d ≥ 2`, the window checker monitors CC on all of `Admissible.stale d`.
For positive `K,S`, `V ≥ 2` and `Covered (min d V) K V S`, its states on
`Within d K V S` use at most 450000 times `lowerBits d K V S`, with additive term
zero. Each checker correct for CC on all of `Admissible.stale d` needs at least
`lowerBits d K V S` bits on this class. -/
theorem monitors_tightBits (d : ℕ) (hd : 2 ≤ d) :
    (windowChecker d).Monitors .cc (Admissible.stale d) ∧
      (windowChecker d).TightBits .cc (Admissible.stale d)
        (fun p : Limits d => Within d p.val.2.1 p.val.2.2 p.val.1)
        (fun p => lowerBits d p.val.2.1 p.val.2.2 p.val.1) 450000 0 := by
  refine ⟨monitors d,fun p => ?_,fun p => ?_⟩
  · obtain ⟨hs,hk,hv,hc⟩ := p.property
    exact usesBits_effective hd hv (upper (le_min hd hv) hk hs (min_le_right _ _) hc)
  · obtain ⟨hs,hk,hv,_⟩ := p.property
    exact needsBits_lower hd hk hs hv

/-- For `d,V ≥ 2`, positive `K,S` and `Covered (min d V) K V S`, the window
checker monitors CC on all of `Admissible.stale d`. On `Within d K V S` it
uses at most 450000 times the sum of costs. Each checker correct for CC on the
full promise needs at least the sum divided by 196, rounded up, on this class. -/
theorem growth_spec (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : 2 ≤ V)
    (hc : Covered (min d V) K V S) :
    (windowChecker d).Monitors .cc (Admissible.stale d) ∧
    (windowChecker d).UsesBits (Within d K V S) (450000 * growth d K V S) ∧
    NeedsBits .cc (Admissible.stale d) (Within d K V S) ((growth d K V S+195)/196) := by
  let p : Limits d := ⟨(S,K,V),hs,hk,hv,hc⟩
  obtain ⟨hm,hu,hl⟩ := monitors_tightBits d hd
  obtain ⟨h₁,h₂⟩ := growth_bounds hd hk hs hv
  refine ⟨hm,(hu p).mono_bits (Nat.mul_le_mul_left 450000 h₁),fun C h b hb => ?_⟩
  have h' : lowerBits d K V S ≤ b := hl p C h b hb
  omega

/-- Fix `d ≥ 2` and `M ≥ 1`. On `Within d K V S` for positive `K,S`,
`S ≤ 2*K` and `2 ≤ V ≤ M*K*min d V`, the window checker uses at most
`max 450000 (115000*M)` times `lowerBits d K V S` with no additive term.
All checkers correct for CC on the whole of `Admissible.stale d` need at
least this lower bound on the same class. -/
theorem tightBits_scale (d M : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ M) :
    (windowChecker d).TightBits .cc (Admissible.stale d)
      (fun p : {p : ℕ × ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 2 ≤ p.2.2 ∧
        p.1 ≤ 2*p.2.1 ∧ p.2.2 ≤ M*p.2.1*min d p.2.2} =>
          Within d p.val.2.1 p.val.2.2 p.val.1)
      (fun p => lowerBits d p.val.2.1 p.val.2.2 p.val.1) (max 450000 (115000*M)) 0 := by
  constructor
  · rintro ⟨⟨S,K,V⟩,hs,hk,hv,hs',hu⟩
    let D := min d V
    change 1 ≤ S at hs
    change 1 ≤ K at hk
    change 2 ≤ V at hv
    change S ≤ 2*K at hs'
    have hD := le_min hd hv
    apply usesBits_effective hd hv
    by_cases hc : Covered D K V S
    · exact (upper hD hk hs (min_le_right _ _) hc).mono_bits
        (Nat.mul_le_mul_right _ (le_max_left _ _))
    have hA : 2 ≤ Nat.clog 2 (V+1) := by
      have h := Nat.le_pow_clog Nat.one_lt_two (V+1)
      by_contra! e
      have := Nat.pow_le_pow_right (by omega : 0 < 2)
        (show Nat.clog 2 (V+1) ≤ 1 by omega)
      omega
    have hk' : 2 ≤ K := by
      by_contra! h
      rw [show K = 1 by omega] at hc
      exact hc (.inr (.inl (by omega)))
    unfold Covered at hc
    have hs'' : 2 ≤ S := by omega
    have hK : 4 ≤ K := by omega
    have h₁ : D*S ≤ V := by
      have : ¬ V ≤ 2*D*S := fun e => hc (.inr (.inr (.inr (.inr (.inl ⟨hk',hs',.inr e⟩)))))
      rw [Nat.mul_assoc] at this
      omega
    have h₂ : K*D ≤ V := by
      have : ¬ V ≤ 3*K*D := fun e => hc (.inr (.inr (.inr (.inr (.inl ⟨hk',hs',.inl e⟩)))))
      rw [Nat.mul_assoc] at this
      omega
    exact (usesBits_scaled hm hD hK hs'' hs' h₁ h₂ hu).mono_bits
      (Nat.mul_le_mul_right _ (le_max_right _ _))
  · intro p
    obtain ⟨hs,hk,hv,_⟩ := p.property
    exact needsBits_lower hd hk hs hv

end IsolationMonitoring.Optimal.CC.Window.All
