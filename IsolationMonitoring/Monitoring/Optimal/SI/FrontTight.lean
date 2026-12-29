module

public import IsolationMonitoring.Monitoring.Optimal.LowerBoundKeys
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontOptimal

/-!
# The SI front checker with limits on keys and sessions

Fix the window size `d`, key limit `M` and value limit `V`. Each family varies the pair
`(S, K)` with `K ≤ M`. The bounds count bits for states on `SI.Within d K V S`. Let `L` be
the lower bound for each checker correct for SI on all of `Admissible.updateStale d`.
The upper bound for the front checker adds `extraBits d M V` to a multiple of `L`.
The theorem `monitors_updateStale` gives correctness separately.

* `tightBits_keys` uses `L = K * ((S - 1) * Nat.log 2 d)` and factor two for `K ≤ S`,
  `d ≤ 3` and `d ≤ V`. The session limit `S` can grow without bound.
* `tightBits_rounds` gives the same comparison for `d ≤ V` and
  `(K - 1) * (S - 1) ≤ K * (d / 2)`. For `2 ≤ K`, this condition also bounds `S`.
* `tightBits_subsets` uses `L = K * (S - 1)` for `K ≤ S`, `2 ≤ d` and `2 ≤ V`.
  The session limit can grow without bound. The factor `Nat.clog 2 d` grows with `d`.

These comparisons do not establish tightness when `K` and `S` both grow without bound.
They do not establish optimal dependence on `d` or `V`, or the need for the additive term.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

/-- Pairs of session and key limits. Each key can have its own writer session. -/
abbrev Limits (M : ℕ) := {p : ℕ × ℕ // p.2 ≤ p.1 ∧ p.2 ≤ M}

private theorem extraBits_mono {K M : ℕ} (d V : ℕ) (h : K ≤ M) :
    extraBits d K V ≤ extraBits d M V := by
  have hk := Nat.mul_le_mul_right d h
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.add_le_add hk h) h)))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h))

/--
Fix `d`, `M` and `V` with `d ≤ 3` and `d ≤ V`. Let `K ≤ M` and `K ≤ S`. There is no upper
limit on `S`. On `SI.Within d K V S`, each checker correct for SI on all of
`Admissible.updateStale d` needs at least `K * ((S - 1) * Nat.log 2 d)` bits. The front
checker uses at most twice this bound plus `extraBits d M V`.
-/
theorem tightBits_keys (d M V : ℕ) (hd : d ≤ 3) (hv : d ≤ V) :
    (checker ℕ ℕ d).TightBits .si (Admissible.updateStale d)
      (fun p : Limits M => SI.Within d p.val.2 V p.val.1)
      (fun p => p.val.2 * ((p.val.1 - 1) * Nat.log 2 d)) 2 (extraBits d M V) := by
  refine ⟨?_, fun p => Optimal.LowerBound.needsBits_updateStale_keys
    (by decide : Level.cc ≤ .si) hd p.property.1 hv⟩
  rintro ⟨⟨S, K⟩, _, hk⟩
  apply (usesBits d K V S).mono_bits
  rw [Nat.mul_assoc 2]
  exact Nat.add_le_add_left (extraBits_mono d V hk) _

/--
Fix `d`, `M` and `V` with `d ≤ V`. Let `K ≤ M` and `(K - 1) * (S - 1) ≤ K * (d / 2)`.
For `2 ≤ K`, this gives `S ≤ 1 + (K * (d / 2)) / (K - 1)`. On `SI.Within d K V S`, each
checker correct for SI on all of `Admissible.updateStale d` needs at least
`K * ((S - 1) * Nat.log 2 d)` bits. The front checker uses at most twice this bound plus
`extraBits d M V`.
-/
theorem tightBits_rounds (d M V : ℕ) (hv : d ≤ V) :
    (checker ℕ ℕ d).TightBits .si (Admissible.updateStale d)
      (fun p : {p : ℕ × ℕ // (p.2 - 1) * (p.1 - 1) ≤ p.2 * (d / 2) ∧ p.2 ≤ M} =>
        SI.Within d p.val.2 V p.val.1)
      (fun p => p.val.2 * ((p.val.1 - 1) * Nat.log 2 d)) 2 (extraBits d M V) := by
  refine ⟨?_, fun p => Optimal.LowerBound.needsBits_keys
    (by decide : Level.cc ≤ .si) hv p.property.1⟩
  rintro ⟨⟨S, K⟩, _, hk⟩
  apply (usesBits d K V S).mono_bits
  rw [Nat.mul_assoc 2]
  exact Nat.add_le_add_left (extraBits_mono d V hk) _

private theorem code_bound (d K V S : ℕ) (hd : 2 ≤ d) :
    (checker ℕ ℕ d).UsesBits (SI.Within d K V S)
      (Nat.clog 2 d * (K * (S - 1)) + extraBits d K V) := by
  apply (usesBits_code d K V S).mono_bits
  have hl : Nat.clog 2 d ≤ 2 * Nat.log 2 d := by
    have := Nat.log_pos Nat.one_lt_two hd
    have := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self Nat.one_lt_two d).le
    omega
  have h : S * K * Nat.clog 2 d ≤ (S - 1) * K * Nat.clog 2 d + K * (2 * Nat.log 2 d) := by
    have h' := Nat.mul_le_mul_right (Nat.clog 2 d)
      (Nat.mul_le_mul_right K (show S ≤ S - 1 + 1 by omega))
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at h'
    exact h'.trans (Nat.add_le_add_left (Nat.mul_le_mul_left K hl) _)
  rw [Nat.add_mul S, Nat.add_mul]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right h _) _) _) ?_
  unfold extraBits
  exact le_of_eq (by ring)

/--
Fix `d`, `M` and `V` with `2 ≤ d` and `2 ≤ V`. Let `K ≤ M` and `K ≤ S`. There is no upper
limit on `S`. On `SI.Within d K V S`, each checker correct for SI on all of
`Admissible.updateStale d` needs at least `K * (S - 1)` bits. The front checker uses at most
`Nat.clog 2 d` times this bound plus `extraBits d M V`. The factor grows with the window size.
-/
theorem tightBits_subsets (d M V : ℕ) (hd : 2 ≤ d) (hv : 2 ≤ V) :
    (checker ℕ ℕ d).TightBits .si (Admissible.updateStale d)
      (fun p : Limits M => SI.Within d p.val.2 V p.val.1)
      (fun p => p.val.2 * (p.val.1 - 1)) (Nat.clog 2 d) (extraBits d M V) := by
  refine ⟨?_, fun p => Optimal.LowerBound.needsBits_subsets
    (by decide : Level.cc ≤ .si) hd p.property.1 hv⟩
  rintro ⟨⟨S, K⟩, _, hk⟩
  exact (code_bound d K V S hd).mono_bits (Nat.add_le_add_left (extraBits_mono d V hk) _)

end IsolationMonitoring.SI.Front
