module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllGrowth

/-!
# Use part of the available tags

With `m = K/4`, use at most `S/(4*m)` versions per source key and at
most this many active sources. The source writers and signal writers
together use at most half the sessions. The remaining sessions select
independent subsets of the signals. With `4 ≤ K ≤ S` and `2 ≤ d ≤ V`
this pays for `S * min S (K * min V (K*d))` bits within a factor of 196.
When `K * min V (K*d) ≤ 96*S`, this count and the previous lower bound
pay for the window checker within a factor of 450000.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.All

open OnlineChecker

variable {d K V S : ℕ}

/-- With `m = K/4` source keys, reserve at most a quarter of the sessions
for sources and at most a quarter for their signals. Count one bit for
each pair of a signal and a remaining session at effective depth `D`. -/
def partialTags (D K V S : ℕ) :=
  let m := K/4
  let a := S/(4*m)
  let w := min (D-1) a
  let c := min V (min (m*w) a)
  c*m*(S-Tags.reserve m w c)

private theorem halves {m a w c : ℕ} (ha : a = S/(4*m)) (hw : w ≤ a) (hc : c ≤ a) :
    2*Tags.reserve m w c ≤ S := by
  have h : 4*(m*a) ≤ S := by rw [ha,← Nat.mul_assoc]; exact Nat.mul_div_le _ _
  have := Nat.mul_le_mul_left m hw
  have := Nat.mul_le_mul_left m hc
  rw [Tags.reserve,Nat.mul_comm c]
  omega

/-- For `d,V ≥ 2` and all key and session limits, each checker correct for
CC on all of `Admissible.stale d` needs at least `partialTags (min d V) K V S`
bits on `Within d K V S`. The prefixes use the reserved writers followed by
the readers. The probes can use sessions beyond the prefix limit. -/
theorem needsBits_partialTags (hd : 2 ≤ d) (hv : 2 ≤ V) :
    NeedsBits .cc (Admissible.stale d) (Within d K V S) (partialTags (min d V) K V S) := by
  let m := K/4
  let a := S/(4*m)
  let w := min (min d V-1) a
  let c := min V (min (m*w) a)
  have h := halves (S := S) (m := m) (a := a) (w := w) (c := c) rfl
    (min_le_right _ _) ((min_le_right _ _).trans (min_le_right _ _))
  exact needsBits_limited d K V S m w c (by unfold m; omega) (by unfold w; omega)
    (by unfold w; omega) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    (by omega)

private theorem pay {T M : ℕ} (hd : 2 ≤ d) (hk : 4 ≤ K) (hs : K ≤ S)
    (ht : T ≤ M*S) (hr : T ≤ K*min V (K*d)) :
    S*T ≤ 2*max 98 (8*M)*partialTags d K V S := by
  let m := K/4
  let a := S/(4*m)
  let w := min (d-1) a
  let c := min V (min (m*w) a)
  let N := max 98 (8*M)
  have key : K ≤ 7*m := by unfold m; omega
  have hp : 1 ≤ m := by unfold m; omega
  have fit : 4*m ≤ S := by unfold m; omega
  have limit : T ≤ N*(a*m) := by
    have ha : 1 ≤ a := (Nat.le_div_iff_mul_le (by omega : 0 < 4*m)).mpr (by simpa)
    have h₁ := Nat.div_add_mod S (4*m)
    have h₂ := Nat.mod_lt S (by omega : 0 < 4*m)
    have h₃ := Nat.mul_le_mul_left (4*m) ha
    rw [Nat.mul_one] at h₃
    have h₄ : S ≤ 2*(4*m*a) := by unfold a at *; omega
    calc
      _ ≤ M*(2*(4*m*a)) := ht.trans (Nat.mul_le_mul_left _ h₄)
      _ = 8*M*(a*m) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right _ _)
  have cover : T ≤ N*(c*m) := by
    unfold c
    rcases le_total V (min (m*w) a) with h | h
    · rw [min_eq_left h]
      calc
        _ ≤ K*V := hr.trans (Nat.mul_le_mul_left _ (min_le_left _ _))
        _ ≤ 7*m*V := Nat.mul_le_mul_right _ key
        _ = 7*(V*m) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by unfold N; omega)
    rw [min_eq_right h]
    by_cases he : a ≤ m*w
    · rw [min_eq_right he]; exact limit
    have hw : w = d-1 := by
      have : w ≤ m*w := by simpa using Nat.mul_le_mul_right w hp
      unfold w at *
      omega
    rw [min_eq_left (by omega : m*w ≤ a)]
    calc
      _ ≤ K*(K*d) := hr.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
      _ ≤ 7*m*(7*m*(2*w)) := Nat.mul_le_mul key (Nat.mul_le_mul key (by omega))
      _ = 98*(m*w*m) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_left _ _)
  have h := halves (S := S) (m := m) (a := a) (w := w) (c := c) rfl
    (min_le_right _ _) ((min_le_right _ _).trans (min_le_right _ _))
  calc
    _ ≤ 2*(S-Tags.reserve m w c)*(N*(c*m)) := Nat.mul_le_mul (by omega) cover
    _ = 2*N*(c*m*(S-Tags.reserve m w c)) := by ring

/-- For `2 ≤ d`, `4 ≤ K ≤ S` and all value limits, 196 times the count
of partial tags pays for `S * min S (K * min V (K*d))`. -/
theorem partialTags_cost (hd : 2 ≤ d) (hk : 4 ≤ K) (hs : K ≤ S) :
    S*min S (K*min V (K*d)) ≤ 196*partialTags d K V S :=
  pay (M := 1) hd hk hs (by rw [Nat.one_mul]; exact min_le_left _ _) (min_le_right _ _)

/-- For `2 ≤ d`, `1 ≤ V`, `4 ≤ K ≤ S` and `K * min V (K*d) ≤ 96*S`, the window checker
on `Within d K V S` uses at most 450000 times the larger of `lowerAt d K V S`
and `partialTags d K V S`. -/
theorem usesBits_partialTags (hd : 2 ≤ d) (hv : 1 ≤ V) (hk : 4 ≤ K) (hs : K ≤ S)
    (ht : K*min V (K*d) ≤ 96*S) :
    (windowChecker d).UsesBits (Within d K V S)
      (450000*max (lowerAt d K V S) (partialTags d K V S)) := by
  have hp : S*(K*min V (K*d)) ≤ 1536*partialTags d K V S := pay hd hk hs ht le_rfl
  have a : K*d*Nat.clog 2 (V+1) ≤ 134*lowerAt d K V S :=
    (costs hd (by omega) (by omega)).1
  have pos : 1 ≤ K*d := Nat.mul_le_mul (show 1 ≤ K by omega) (show 1 ≤ d by omega)
  rcases le_total V (K*d) with h | h
  · rw [min_eq_left h] at ht hp
    apply (usesBits_values_all d K V S).mono_bits
    have le : V ≤ K*V := by simpa using Nat.mul_le_mul_right V (by omega : 1 ≤ K)
    have he : Nat.clog 2 (V+1) ≤ K*V :=
      (Nat.clog_le_of_le_pow Nat.lt_two_pow_self).trans le
    have b : K*V*Nat.clog 2 (V+1) ≤ 96*(S*(K*V)) := by
      rw [Nat.mul_comm (K*V),← Nat.mul_assoc 96]
      exact Nat.mul_le_mul_right _ (he.trans ht)
    have c : (S+2*(K*V))*(K*V) ≤ 193*(S*(K*V)) := by
      rw [← Nat.mul_assoc 193]
      exact Nat.mul_le_mul_right _ (by omega)
    have p : 1 ≤ S*(K*V) :=
      Nat.mul_le_mul (show 1 ≤ S by omega) (show 1 ≤ K*V by omega)
    unfold compactBits
    omega
  · rw [min_eq_right h] at ht hp
    apply (usesBits_code d K V S).mono_bits
    have le : K*d ≤ K*(K*d) := by simpa using Nat.mul_le_mul_right (K*d) (by omega : 1 ≤ K)
    have b : (S+K*d)*rowBits d K ≤ 194*(S*(K*(K*d))) := by
      calc
        _ ≤ 97*S*(K*d*(2*K)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
        _ = _ := by ring
    have p : 1 ≤ S*(K*(K*d)) :=
      Nat.mul_le_mul (show 1 ≤ S by omega) (show 1 ≤ K*(K*d) by omega)
    unfold bits
    omega

end IsolationMonitoring.Optimal.CC.Window.All
