module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowBits
public import IsolationMonitoring.Monitoring.Optimal.EmptyInput
public import IsolationMonitoring.Monitoring.Optimal.LowerBound
public import IsolationMonitoring.Monitoring.Staleness.LowerBoundCausal

/-!
# Lower bounds for CC with arrival staleness

`needsBits` transfers the session lower bound to inputs that permit blind overwrites.
`needsBits_factorial` uses the orders of the writers of one key in a window.
`tightBits` compares the upper and lower bounds as the session limit varies.
The bounds are tight as stated, and the checker can keep marks that no continuation observes.
`not_exact` excludes exactness on the same bounded class for positive session and key
limits, a window of at least two and at least two values.
`causal_sat_ra_not_cc` gives an input with staleness two that separates RA and CC.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open History OnlineChecker
open scoped Nat

/-- With at least one key and `d` available values, every checker correct for CC on
`Admissible.stale d` needs at least `(S - 1) * Nat.log 2 d` bits on the bounded class. -/
theorem needsBits (d K V S : ℕ) (hk : 1 ≤ K) (hv : d ≤ V) :
    NeedsBits .cc (Admissible.stale d)
      (fun l => Admissible.stale d l ∧ NamesBelow S K V l) ((S - 1) * Nat.log 2 d) := by
  refine NeedsBits.mono (P' := SI.Within d K V S) ?_ (fun _ h =>
    ⟨⟨h.1.1.writerFirst, h.1.2⟩, h.2⟩)
  intro C hm
  exact LowerBound.needsBits_updateStale le_rfl d K V S hk hv C
    (hm.mono fun _ h => ⟨h.1.writerFirst, h.2⟩)

/-- Let `d ≤ V`. Each checker correct for CC on `Admissible.stale d` needs at least
`Nat.clog 2 (d !)` bits on the admissible inputs with `NamesBelow 2 1 V`.
The `d !` writer orders give this bound. -/
theorem needsBits_factorial_clog (d V : ℕ) (hv : d ≤ V) :
    NeedsBits .cc (Admissible.stale d)
      (fun l => Admissible.stale d l ∧ NamesBelow 2 1 V l) (Nat.clog 2 (d !)) := by
  intro C hm b hb
  apply Nat.clog_le_of_le_pow
  apply Staleness.Window.factorial_le_two_pow_of_cc_le le_rfl le_rfl hv
    (hm.mono fun _ h => h.2.2.1)
  apply hb.mono
  rintro _ ⟨π, rfl⟩
  refine ⟨Staleness.Window.stale_u π d, fun a ha => ⟨?_, Staleness.Window.boundedInput_u π hv a ha⟩⟩
  rw [(IsolationMonitoring.OneKey.oneSession_u π).2 a ha |>.1]
  exact Nat.zero_lt_two

/-- For one key, two sessions and at least `d` values, at least `Nat.log 2 (d !)` bits
are necessary on the bounded class for every checker correct for CC on `Admissible.stale d`. -/
theorem needsBits_factorial (d V : ℕ) (hv : d ≤ V) :
    NeedsBits .cc (Admissible.stale d)
      (fun l => Admissible.stale d l ∧ NamesBelow 2 1 V l) (Nat.log 2 (d !)) :=
  fun C hm b hb => (Nat.log_le_clog _ _).trans (needsBits_factorial_clog d V hv C hm b hb)

/-- Fix `1 ≤ K` and `d ≤ V`. Compare codes on inputs in `Admissible.stale d` with
`NamesBelow S K V`. The lower bound applies to each checker correct for CC on all
of `Admissible.stale d`. For `2 ≤ d`, both bounds grow linearly in `S`.
The factor `rowBits d K = K * d * (K + 1)` grows with `d` and `K`.
The additive term `extraBits d K V` is independent of `S`. For `d ≤ 1`, zero bits suffice. -/
theorem tightBits (d K V : ℕ) (hk : 1 ≤ K) (hv : d ≤ V) :
    (windowChecker d).TightBits .cc (Admissible.stale d)
      (fun S l => Admissible.stale d l ∧ NamesBelow S K V l)
      (fun S => (S - 1) * Nat.log 2 d) (rowBits d K) (extraBits d K V) :=
  ⟨usesBits d K V, fun S => needsBits d K V S hk hv⟩

/-- With at least one session, one key, two values and a window of at least two, no checker
correct for CC on all of `Admissible.stale d` is exact on the bounded class. The empty
input shares no distinguishing continuation with either order of two writes. A read in
the writer session distinguishes the two orders. -/
theorem not_exact {d K V S : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ K) (hv : 2 ≤ V) (hs : 1 ≤ S)
    {C : OnlineChecker ℕ ℕ} (hm : C.Monitors .cc (Admissible.stale d)) :
    ¬ C.Exact .cc (Admissible.stale d) (fun l => Admissible.stale d l ∧ NamesBelow S K V l) := by
  have h₁ : NamesBelow 1 1 2 (Forget.twoWrites 0 1) := by decide
  have h₂ : NamesBelow 1 1 2 (Forget.twoWrites 1 0) := by decide
  exact not_exact_of_distinguishable (fun _ h => h.1) hm
    ⟨⟨Admissible.writerFirst_nil, Staleness.fresh_nil d⟩, namesBelow_nil⟩
    ⟨stale_twoWrites_zero_one d, h₁.mono hs hk hv⟩
    ⟨stale_twoWrites_one_zero d, h₂.mono hs hk hv⟩
    (Staleness.sat_of_fresh_one .cc (stale_twoWrites_zero_one 1).1.1
      (stale_twoWrites_zero_one 1).2)
    (Staleness.sat_of_fresh_one .cc (stale_twoWrites_one_zero 1).1.1
      (stale_twoWrites_one_zero 1).2)
    (distinguishable_twoWrites_stale hd (by decide))

/-- For every bound of at least two, the two-key input `ManyKeys.causal` is admissible.
It satisfies RA and violates CC. The window checker rejects it. -/
theorem causal_sat_ra_not_cc {d : ℕ} (hd : 2 ≤ d) :
    Admissible.stale d ManyKeys.causal ∧ ofTrace ManyKeys.causal ⊨ .ra ∧
      ¬ ofTrace ManyKeys.causal ⊨ .cc ∧ (windowChecker d).verdictAfter ManyKeys.causal = false := by
  obtain ⟨hw, hr, hc, _⟩ := ManyKeys.causal_sat_ra_not_cc
  have hf : Staleness.Fresh 2 ManyKeys.causal := by
    unfold Staleness.Fresh
    rw [List.forall_prefix_concat_iff]
    decide +kernel
  have h : Admissible.stale d ManyKeys.causal := ⟨hw, hf.mono hd⟩
  exact ⟨h, hr, hc, Bool.eq_false_iff.mpr (mt (monitors d _ h).mp hc)⟩

end IsolationMonitoring.Optimal.CC.Window
