module

public import IsolationMonitoring.Monitoring.Optimal.LowerBound
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontBits
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The SI front checker and the lower bound in the number of sessions

The input has no blind overwrite and arrival staleness at most `d`.
`monitors_updateStale` gives correctness on this set.
`state_size` bounds the number of entries in the two finite maps.
`tightBits` compares the bit bound of the front checker with the lower bound on the
sets `SI.Within d K V S` for each number of sessions `S`. The factor is `2 * K`.
A bound of `b` bits gives an injective code for the states that the checker reaches
on a set. Thus the number of these states is at most `2 ^ b`.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

/-- With no blind overwrite and arrival staleness at most `d`, the front checker monitors SI
for any number of keys. -/
theorem monitors_updateStale {κ ν : Type} [DecidableEq κ] [DecidableEq ν] (d : ℕ) :
    (checker κ ν d).Monitors .si (Admissible.updateStale d) := monitors d

/-- On an accepted input in `SI.Within d K V S`, the state stores at most `K` windows,
`K * d` values in these windows and `(S + (K * d + K)) * K` minimum lags. -/
theorem state_size {d K V S : ℕ} {l : List (Arrival ℕ ℕ)} {σ : Core ℕ ℕ}
    (h : SI.Within d K V S l) (hs : (checker ℕ ℕ d).run l = some σ) :
    σ.windows.keys.card ≤ K ∧ (∑ k ∈ σ.windows.keys, (σ.window k).length) ≤ K * d ∧
      σ.lags.keys.card ≤ (S + (K * d + K)) * K := by
  have hf := fits_run h.1.1 h.1.2 h.2 hs
  have hw : σ.windows.keys.card ≤ K := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_range K).le
    intro k hk
    obtain ⟨⟨v, vs⟩, he⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hk)
    have hv : (σ.window k)[0]? = some v := by simp [Core.window, he]
    exact Finset.mem_range.mpr (hf.window hv).1
  refine ⟨hw, ?_, ?_⟩
  · have hi := run_spec h.1.1 h.1.2
    rw [hs] at hi
    change Inv d l σ at hi
    refine le_trans (Finset.sum_le_card_nsmul _ _ _ ?_) (Nat.mul_le_mul_right d hw)
    intro k _
    rw [hi.window]
    exact List.length_take_le _ _
  let rs := (Finset.univ : Finset (Index d K S)).image role
  have hr : rs.card ≤ S + (K * d + K) := by
    refine Finset.card_image_le.trans ?_
    simp [Index]
  have hp : σ.lags.keys ⊆ rs ×ˢ Finset.range K := by
    rintro ⟨r, k⟩ hk
    obtain ⟨i, he⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hk)
    obtain ⟨hlt, _, u, rfl⟩ := hf.front (r := r) (k := k) he
    exact Finset.mk_mem_product (Finset.mem_image_of_mem _ (Finset.mem_univ u))
      (Finset.mem_range.mpr hlt)
  refine (Finset.card_le_card hp).trans ?_
  rw [Finset.card_product, Finset.card_range]
  exact Nat.mul_le_mul_right _ hr

/-- Fix `d`, `K ≥ 1` and `V ≥ d`. Vary only the session limit `S`.
Each checker correct for SI on `Admissible.updateStale d` needs at least
`(S - 1) * Nat.log 2 d` bits on `SI.Within d K V S`.
The upper bound for this checker uses the factor `2 * K` and adds `extraBits d K V`.
For `d ≥ 2`, the bounds give linear growth in `S`.
The lower bound is zero exactly when `d ≤ 1` or `S ≤ 1`.
For `d ≤ 1`, the upper bound is independent of `S`. -/
theorem tightBits (d K V : ℕ) (hk : 1 ≤ K) (hv : d ≤ V) :
    (checker ℕ ℕ d).TightBits .si (Admissible.updateStale d) (SI.Within d K V)
      (fun S => (S - 1) * Nat.log 2 d) (2 * K) (extraBits d K V) :=
  ⟨usesBits d K V, fun S =>
    Optimal.LowerBound.needsBits_updateStale (by decide : Level.cc ≤ .si) d K V S hk hv⟩

end IsolationMonitoring.SI.Front
