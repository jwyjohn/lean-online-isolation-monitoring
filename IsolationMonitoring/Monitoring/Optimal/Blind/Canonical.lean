module

public import IsolationMonitoring.Monitoring.Optimal.Canonical
public import IsolationMonitoring.Monitoring.Optimal.Blind.Bounds
public import IsolationMonitoring.Monitoring.Optimal.Blind.Wide
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactLabels

/-!
# Canonical comparisons for blind overwrites

The canonical checker is noncomputable and is not an algorithm. For SI and SER
on `Admissible.stale d`, labels for the ordered windows and the sets of versions
give a comparison with each checker that monitors SI or SER on
`Admissible.stale d` when at least four keys are available. `CC.Window.All.Within`
names the class of inputs used in the comparison. The factor is 362 and the
additive term is zero. Fewer than four keys remain outside this comparison.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind.Canonical

open OnlineChecker

variable {I : Level} {d K V S b : ℕ}

private theorem futures_le (hi : .si ≤ I) (hd : 2 ≤ d) (hk : 4 ≤ K) (hv : 2 ≤ V)
    (hs : 1 ≤ S) (C : OnlineChecker ℕ ℕ) (hm : C.Monitors I (Admissible.stale d))
    (hb : C.UsesBits (CC.Window.All.Within d K V S) b) :
    CC.Window.Query.futuresBits d K V ≤ 361 * b := by
  have hwin := IsolationMonitoring.Optimal.Blind.window_le_bits
    hi hd (by omega : 1 ≤ K) hv hs hm hb
  have hwin' : CC.Window.Query.windowBits d K V ≤ 353 * b := by
    unfold CC.Window.Query.windowBits
    by_cases hD : min d V = 2
    · rw [hD] at hwin ⊢
      simp at hwin
      exact hwin.trans (by omega)
    · simp [hD] at hwin
      exact hwin
  have hgap : (K - 3) * (V - 1) ≤ b :=
    needsBits_wide hi hd hk hv hs C hm b hb
  have hkv : K * V ≤ 8 * ((K - 3) * (V - 1)) := by
    have h := Nat.mul_le_mul (show K ≤ 4 * (K - 3) by omega)
      (show V ≤ 2 * (V - 1) by omega)
    calc
      K * V ≤ (4 * (K - 3)) * (2 * (V - 1)) := h
      _ = 8 * ((K - 3) * (V - 1)) := by ring
  unfold CC.Window.Query.futuresBits
  calc
    K * V + CC.Window.Query.windowBits d K V ≤
        8 * ((K - 3) * (V - 1)) + 353 * b := Nat.add_le_add hkv hwin'
    _ ≤ 8 * b + 353 * b := Nat.add_le_add_right (Nat.mul_le_mul_left 8 hgap) _
    _ = 361 * b := by omega

/-- The canonical checker compares with every checker that monitors SI or SER
on `Admissible.stale d`. On each `All.Within` class with `K ≥ 4`, `V ≥ 2`,
and `S ≥ 1`, its state code has at most 362 times the bits of that checker.
The canonical checker is noncomputable and is not an algorithm. -/
theorem withinFactor (hi : .si ≤ I) (hd : 2 ≤ d) :
    (IsolationMonitoring.Optimal.Canonical.checker I (Admissible.stale d)).WithinFactor
      I (Admissible.stale d)
      (fun p : {p : ℕ × ℕ × ℕ // 1 ≤ p.1 ∧ 4 ≤ p.2.1 ∧ 2 ≤ p.2.2} =>
        CC.Window.All.Within d p.val.2.1 p.val.2.2 p.val.1)
      362 0 := by
  intro p C hm b hb
  rcases p with ⟨⟨S, K, V⟩, hp⟩
  change C.UsesBits (CC.Window.All.Within d K V S) b at hb
  obtain ⟨φ, hφ⟩ := CC.Window.Query.futures_labels d K V S
  have hc := IsolationMonitoring.Optimal.Canonical.usesBits_labels
    I (Admissible.stale d) (CC.Window.All.Within d K V S) φ hφ C hm hb
  have hf0 := futures_le hi hd hp.2.1 hp.2.2 hp.1 C hm hb
  have hf : CC.Window.Query.futuresBits d K V ≤ 361 * b := by
    simpa using hf0
  change (IsolationMonitoring.Optimal.Canonical.checker I (Admissible.stale d)).UsesBits
    (CC.Window.All.Within d K V S) (362 * b)
  have hfb : CC.Window.Query.futuresBits d K V + b ≤ 362 * b := by omega
  exact hc.mono_bits hfb

/-- The canonical checker monitors `I`, has exact relative states on every
class, and satisfies the 362-factor comparison on the stated `All.Within`
classes. It is noncomputable and is not an algorithm. -/
theorem guarantees_withinFactor (hi : .si ≤ I) (hd : 2 ≤ d) :
    (IsolationMonitoring.Optimal.Canonical.checker I
      (Admissible.stale d : List (Arrival ℕ ℕ) → Prop)).Monitors
        I (Admissible.stale d) ∧
    (IsolationMonitoring.Optimal.Canonical.checker I
      (Admissible.stale d : List (Arrival ℕ ℕ) → Prop)).ExactRel
        I (Admissible.stale d) (Admissible.stale d) ∧
    (IsolationMonitoring.Optimal.Canonical.checker I
      (Admissible.stale d : List (Arrival ℕ ℕ) → Prop)).WithinFactor
      I (Admissible.stale d)
      (fun p : {p : ℕ × ℕ × ℕ // 1 ≤ p.1 ∧ 4 ≤ p.2.1 ∧ 2 ≤ p.2.2} =>
        CC.Window.All.Within d p.val.2.1 p.val.2.2 p.val.1)
      362 0 := by
  exact ⟨IsolationMonitoring.Optimal.Canonical.monitors I
      (Admissible.stale d : List (Arrival ℕ ℕ) → Prop),
    IsolationMonitoring.Optimal.Canonical.exactRel I
      (Admissible.stale d : List (Arrival ℕ ℕ) → Prop)
      (Admissible.stale d : List (Arrival ℕ ℕ) → Prop),
    withinFactor hi hd⟩

end IsolationMonitoring.Optimal.Blind.Canonical
