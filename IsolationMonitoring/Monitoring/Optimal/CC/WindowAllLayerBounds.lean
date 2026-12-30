module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllGroupCost
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllLayerBits
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllOptimal
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllPartialTags
public import Mathlib.Data.Nat.Sqrt

/-!
# Compare the length code with the choices in rounds

Use at most half the effective depth for the width of a round.
The `2*m+m*m` sessions of a round fit when `m+1 ≤ Nat.sqrt (S+1)`.
For one key and `2 ≤ d ≤ V ≤ 32*d`, `usesBits_layers` compares the
window checker with the maximum of the previous bound, the bound
from rounds, the partial tags and the prefix choices in groups.
This comparison allows all positive
session limits. The sum of costs uses a square root for the rounds.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.All

open OnlineChecker

variable {d K V S : ℕ}

/-- The width of a round at effective depth `D` and session limit `S`.
The round uses two versions per row and `2*m+m*m` sessions at width `m`. -/
def width (D S : ℕ) := min (D/2) (Nat.sqrt (S+1)-1)

/-- At effective depth `D`, each full round contributes one bit per
pair of a row and a column. Width zero contributes zero bits. -/
def layerBits (D S : ℕ) :=
  let m := width D S
  D/(2*m)*(m*m)

/-- Take the maximum of `lowerBits`, the choices of edges on key zero,
the partial tags and the choices in groups at effective depth `min d V`. -/
def extendedLower (d K V S : ℕ) :=
  max (lowerBits d K V S) (max (layerBits (min d V) S)
    (max (partialTags (min d V) K V S) (groupBits K V S)))

private theorem fits (D S : ℕ) : 2*width D S+width D S*width D S ≤ S := by
  have h : width D S + 1 ≤ Nat.sqrt (S+1) := by
    have : 0 < Nat.sqrt (S+1) := Nat.sqrt_pos.mpr (Nat.succ_pos S)
    unfold width
    omega
  have he := (Nat.mul_le_mul h h).trans (Nat.sqrt_le (S+1))
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at he
  omega

/-- For `d,V ≥ 2` and positive `K,S`, each checker correct for CC on
all of `Admissible.stale d` needs at least `extendedLower d K V S` bits
on `Within d K V S`. -/
theorem needsBits_extended (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : 2 ≤ V) :
    NeedsBits .cc (Admissible.stale d) (Within d K V S) (extendedLower d K V S) := by
  let D := min d V
  let m := width D S
  let w := D/(2*m)
  have fit : 2*(w*m) ≤ D := by
    rw [← Nat.mul_assoc,Nat.mul_comm 2 w,Nat.mul_assoc]
    exact Nat.div_mul_le_self _ _
  intro C h b hb
  exact max_le (needsBits_lower hd hk hs hv C h b hb) (max_le
    (needsBits_layers d K V S w m hd (fit.trans (min_le_left _ _)) hk
      (fit.trans (min_le_right _ _)) (fits D S) C h b hb)
    (max_le (needsBits_partialTags hd hv C h b hb) (needsBits_groupBits hd C h b hb)))

private theorem full (D S : ℕ) : D*width D S ≤ 4*layerBits D S := by
  let m := width D S
  have bound : 2*m ≤ D := by unfold m width; omega
  change D*m ≤ 4*(D/(2*m)*(m*m))
  by_cases hz : m = 0
  · simp [hz]
  have hp : 0 < 2*m := by omega
  have h := Nat.div_add_mod D (2*m)
  have rem := Nat.mod_lt D hp
  have ge : 1 ≤ D/(2*m) := (Nat.le_div_iff_mul_le hp).mpr (by simpa)
  have he := Nat.mul_le_mul_left (2*m) ge
  rw [Nat.mul_one] at he
  have hm : D ≤ 2*(2*m*(D/(2*m))) := by omega
  exact (Nat.mul_le_mul_right m hm).trans (le_of_eq (by ring))

private theorem names (hd : 2 ≤ d) (h : V ≤ 32*d) :
    Nat.clog 2 (V+1) ≤ 7*Nat.log 2 d := by
  have h₁ : 1 ≤ Nat.log 2 d := Nat.log_pos Nat.one_lt_two hd
  have h₂ : d+1 ≤ 2^(Nat.log 2 d+1) := Nat.lt_pow_succ_log_self Nat.one_lt_two d
  apply Nat.clog_le_of_le_pow
  calc
    _ ≤ 32*(d+1) := by omega
    _ ≤ 2^5*2^(Nat.log 2 d+1) := Nat.mul_le_mul_left 32 h₂
    _ ≤ _ := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Suppose `2 ≤ d ≤ V`, `V ≤ 32*d` and `1 ≤ S`. For one key the window
checker uses at most `45000*extendedLower d 1 V S` bits on `Within d 1 V S`. -/
theorem usesBits_layers (hd : 2 ≤ d) (hv : d ≤ V) (hs : 1 ≤ S) (h : V ≤ 32*d) :
    (windowChecker d).UsesBits (Within d 1 V S) (45000*extendedLower d 1 V S) := by
  let L := extendedLower d 1 V S
  have hl : lowerAt d 1 V S ≤ L := by
    simp only [L,extendedLower,lowerBits,min_eq_left hv]
    exact le_max_left _ _
  have hm : d*width d S ≤ 4*L := by
    apply (full d S).trans
    unfold L extendedLower
    rw [min_eq_left hv]
    exact Nat.mul_le_mul_left _ ((le_max_left _ _).trans (le_max_right _ _))
  have a : d*Nat.clog 2 (V+1) ≤ 134*L := by
    have he := (costs (V := V) hd (le_refl 1) hs).1
    rw [Nat.one_mul] at he
    exact he.trans (Nat.mul_le_mul_left _ hl)
  have b : (S-1)*Nat.log 2 d ≤ L := by
    apply le_trans _ hl
    unfold lowerAt
    omega
  have c : d ≤ d*Nat.clog 2 (V+1) := by
    simpa using Nat.mul_le_mul_left d (Nat.clog_pos Nat.one_lt_two (by omega : 1 < V+1))
  have e : S*Nat.clog 2 (V+1) ≤ 141*L := by
    have he := Nat.mul_le_mul_left (S-1) (names hd h)
    rw [Nat.mul_left_comm _ 7] at he
    have hc : Nat.clog 2 (V+1) ≤ d*Nat.clog 2 (V+1) := by
      simpa using Nat.mul_le_mul_right (Nat.clog 2 (V+1)) (by omega : 1 ≤ d)
    rw [← Nat.sub_add_cancel hs,Nat.add_mul,Nat.one_mul]
    omega
  change (windowChecker d).UsesBits _ (45000*L)
  by_cases hw : d/2 ≤ Nat.sqrt (S+1)-1
  · apply (usesBits_one d V S).mono_bits
    have hw' : d ≤ 3*width d S := by unfold width; omega
    have cost := Nat.mul_le_mul_left d (h.trans (Nat.mul_le_mul_left 32 hw'))
    rw [Nat.mul_left_comm d 32,Nat.mul_left_comm d 3] at cost
    rw [oneBits,Nat.add_mul]
    omega
  let k := Nat.sqrt (S+1)+1
  have fit : S ≤ k*k := (Nat.le_succ _).trans (Nat.lt_succ_sqrt (S+1)).le
  apply (usesBits_lengths d V S k (Nat.succ_pos _) fit).mono_bits
  have hw' : k ≤ width d S + 2 := by unfold width k; omega
  have cost := Nat.mul_le_mul h hw'
  rw [Nat.mul_assoc,Nat.mul_add d,Nat.mul_two] at cost
  have val := Nat.mul_le_mul_right (Nat.clog 2 (V+1)) h
  rw [Nat.mul_assoc] at val
  rw [lengthBits,Nat.add_mul,Nat.add_mul]
  omega

/-- Add the costs of the one-key order, partial tags and prefix groups to `growth`.
The order term uses `min d V` times the smaller of this depth and the
integer square root of `S+1`. -/
def extendedGrowth (d K V S : ℕ) :=
  let D := min d V
  growth d K V S + D*min D (Nat.sqrt (S+1)) + partialTags D K V S + groupBits K V S

private theorem round_cost (D S : ℕ) :
    layerBits D S ≤ D*min D (Nat.sqrt (S+1)) ∧
    D*min D (Nat.sqrt (S+1)) ≤ 8*layerBits D S+D := by
  let m := width D S
  have lo : m ≤ min D (Nat.sqrt (S+1)) := by unfold m width; omega
  have hi : min D (Nat.sqrt (S+1)) ≤ 2*m+1 := by unfold m width; omega
  have fit : D/(2*m)*m ≤ D := by
    have h := Nat.mul_div_le D (2*m)
    rw [Nat.mul_assoc,Nat.mul_comm m] at h
    omega
  constructor
  · rw [layerBits]
    exact (le_of_eq (Nat.mul_assoc _ _ _).symm).trans (Nat.mul_le_mul fit lo)
  have he := Nat.mul_le_mul_left D hi
  rw [Nat.mul_add,Nat.mul_left_comm D 2,Nat.mul_one] at he
  have h : D*m ≤ 4*layerBits D S := full D S
  omega

/-- For `d,V ≥ 2` and positive `K,S`, the sum of costs lies between the
extended lower bound and 242 times that bound. -/
theorem extendedGrowth_bounds (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : 2 ≤ V) :
    extendedLower d K V S ≤ extendedGrowth d K V S ∧
      extendedGrowth d K V S ≤ 242*extendedLower d K V S := by
  obtain ⟨ha,hb⟩ := growth_bounds hd hk hs hv
  obtain ⟨he,hf⟩ := round_cost (min d V) S
  have h : min d V ≤ 36*lowerBits d K V S := by
    have h₁ : min d V ≤ K*min d V := by simpa using Nat.mul_le_mul_right (min d V) hk
    have h₂ : K*min d V ≤ K*min d V*min S K := by
      simpa using Nat.mul_le_mul_left (K*min d V) (le_min hs hk)
    exact h₁.trans (h₂.trans (costs (V := V) (le_min hd hv) hk hs).2.2.1)
  simp only [extendedGrowth,extendedLower]
  omega

end IsolationMonitoring.Optimal.CC.Window.All
