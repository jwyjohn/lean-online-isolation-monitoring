module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountFull
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountLower
public import IsolationMonitoring.Monitoring.Staleness.Serial

/-!
# Joint bounds in the session, key and staleness limits for SI

Assume `2 ≤ d`, `K ≤ S` and `V = d`. Take the largest of three lower bounds.
They count the information in the sessions, the paths between writers, and the
orders of the versions. The upper bound is at most 61 times this maximum. The
factor is independent of all parameters. There is no additive term or key cap.

A bit bound gives an injective code of the states reached on `SI.Within d K V S`.
The lower bound is for each checker correct for SI on all of `Admissible.updateStale d`.
It also holds when `V ≥ d`.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open OnlineChecker Staleness

/-- Take the largest of the session, path and window order bounds. -/
def jointBits (d K S : ℕ) : ℕ :=
  max ((S - 1) * sessionRate d K)
    (max ((d - 1) * (K / 2) ^ 2) (K * Nat.log 2 (Nat.factorial d)))

/-- With one session available per key, all three bounds apply for `2 ≤ d ≤ V`.
The comparison checkers must be correct on all of `Admissible.updateStale d`. -/
theorem needsBits_joint (d K V S : ℕ) (hd : 2 ≤ d) (hs : K ≤ S) (hv : d ≤ V) :
    NeedsBits .si (Admissible.updateStale d) (SI.Within d K V S) (jointBits d K S) := by
  intro C hc b hb
  have hi : Level.cc ≤ .si := by decide
  refine max_le (needsBits_count hi hd hs hv C hc b hb)
    (max_le (needsBits_paths d K V S hs hv C hc b hb) ?_)
  rcases Nat.eq_zero_or_pos K with rfl | hk
  · simp
  · exact Optimal.LowerBound.needsBits_windows hi hk (hk.trans_le hs) hv C hc b hb

private theorem window_estimate {d : ℕ} (hd : 2 ≤ d) :
    d * Nat.clog 2 (d + 1) ≤ 9 * Nat.log 2 (Nat.factorial d) := by
  let t := d / 2
  have ht : 1 ≤ t := by unfold t; omega
  have hp : t * Nat.log 2 (t + 1) ≤ Nat.log 2 (Nat.factorial d) := by
    apply Nat.le_log_of_pow_le Nat.one_lt_two
    rw [Nat.mul_comm t, Nat.pow_mul]
    have hh := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero t)) t
    have hm := Nat.mul_le_mul_right ((t + 1) ^ t) (Nat.factorial_pos t)
    rw [Nat.one_mul] at hm
    exact hh.trans (hm.trans (Nat.factorial_mul_pow_le_factorial.trans
      (Nat.factorial_le (by unfold t; omega))))
  have hl : Nat.clog 2 (d + 1) ≤ 3 * Nat.log 2 (t + 1) := by
    have h : Nat.clog 2 (d + 1) ≤ Nat.log 2 (t + 1) + 1 + 1 := by
      apply Nat.clog_le_of_le_pow
      rw [Nat.pow_succ]
      have h₁ := Nat.lt_pow_succ_log_self Nat.one_lt_two (t + 1)
      have h₂ : d ≤ 2*t+1 := by unfold t; omega
      omega
    have := Nat.log_pos Nat.one_lt_two (show 2 ≤ t + 1 by omega)
    omega
  calc
    _ ≤ 3 * t * (3 * Nat.log 2 (t + 1)) := Nat.mul_le_mul (by unfold t; omega) hl
    _ = 9 * (t * Nat.log 2 (t + 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 9 hp

/-- For `2 ≤ d`, `V = d` and `1 ≤ K ≤ S`, the full code bound is at most
61 times the joint bound. -/
theorem full_estimate {d K S : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ K) (hs : K ≤ S) :
    fullBits d K d S ≤ 61 * jointBits d K S := by
  have hu : (S - 1) * sessionRate d K ≤ jointBits d K S := le_max_left _ _
  have hp : (d - 1) * (K / 2) ^ 2 ≤ jointBits d K S :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hw : K * Nat.log 2 (Nat.factorial d) ≤ jointBits d K S :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hd' : 1 ≤ Nat.log 2 (Nat.factorial d) :=
    Nat.log_pos Nat.one_lt_two (hd.trans (Nat.self_le_factorial _))
  have hpos : 1 ≤ jointBits d K S := (Nat.mul_le_mul hk hd').trans hw
  have h₁ : K * d * Nat.clog 2 (d + 1) ≤ 9 * jointBits d K S := by
    rw [Nat.mul_assoc]
    have := Nat.mul_le_mul_left K (window_estimate hd)
    rw [Nat.mul_left_comm K 9] at this
    exact this.trans (Nat.mul_le_mul_left 9 hw)
  have h₂ : K * K * (2 * d + 1) ≤ 45 * jointBits d K S := by
    by_cases he : K = 1
    · subst K
      rw [Nat.one_mul]
      have h : d ≤ 1 * d * Nat.clog 2 (d + 1) := by
        have hm : 1 ≤ Nat.clog 2 (d + 1) :=
          le_trans (Nat.log_pos Nat.one_lt_two (by omega)) (Nat.log_le_clog _ _)
        simpa using Nat.mul_le_mul_left d hm
      omega
    have h := Nat.mul_le_mul (Nat.mul_le_mul (show K ≤ 3 * (K / 2) by omega)
      (show K ≤ 3 * (K / 2) by omega)) (show 2*d+1 ≤ 5*(d-1) by omega)
    exact h.trans ((le_of_eq (by ring :
      3 * (K / 2) * (3 * (K / 2)) * (5 * (d - 1)) =
        45 * ((d - 1) * (K / 2) ^ 2))).trans (Nat.mul_le_mul_left 45 hp))
  have h₃ : S * sessionBits d K ≤ 6 * jointBits d K S := by
    by_cases he : S = 1
    · have hK : K = 1 := by omega
      subst K S
      have h : sessionRate d 1 ≤ jointBits d 1 1 := by
        rw [sessionRate, Nat.one_mul, Nat.sub_add_cancel (by omega)]
        rw [Nat.one_mul] at hw
        exact max_le hpos ((Nat.log_mono_right (Nat.self_le_factorial _)).trans hw)
      have := sessionBits_le d 1
      rw [Nat.one_mul]
      omega
    calc
      _ ≤ 2 * (S - 1) * (3 * sessionRate d K) :=
        Nat.mul_le_mul (by omega) (sessionBits_le d K)
      _ = 6 * ((S - 1) * sessionRate d K) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 6 hu
  unfold fullBits
  omega

/-- With a key limit of zero, each input in the bounded class leaves the state empty. -/
theorem no_keys {d S V : ℕ} (l : List (Arrival ℕ ℕ)) (hl : SI.Within d 0 V S l) :
    (checker ℕ ℕ d).run l = some Core.empty := by
  have hf : Fresh 1 l := by
    intro p a hp kv hkv
    have ha := hp.subset (List.mem_append_right p (List.mem_singleton_self a))
    exact (Nat.not_lt_zero _ (hl.2.of_mem_extReads ha hkv).1).elim
  cases he : (checker ℕ ℕ d).run l with
  | none =>
    have h := run_spec hl.1.1 hl.1.2
    rw [he] at h
    exact (h (sat_of_fresh_one .si hl.1.1.writerFirst.1 hf)).elim
  | some σ =>
    have h := fits_run hl.1.1 hl.1.2 hl.2 he
    apply congrArg some
    apply Core.ext
    · funext k
      apply List.ext_getElem?
      intro i
      cases e : (σ.window k)[i]? with
      | none => simp [Core.empty, Core.window]
      | some v => exact (Nat.not_lt_zero _ (h.window e).1).elim
    · funext a k
      cases e : σ.front a k with
      | none => rfl
      | some j => exact (Nat.not_lt_zero _ (h.front e).1).elim

/-- For `V = d ≥ 2` and `K ≤ S`, the factor is 61 with no additive term.
There is no cap on the keys. The lower bound compares all checkers correct for SI
on `Admissible.updateStale d`. -/
theorem tightBits_joint (d : ℕ) (hd : 2 ≤ d) :
    (checker ℕ ℕ d).TightBits .si (Admissible.updateStale d)
      (fun p : {p : ℕ × ℕ // p.2 ≤ p.1} => SI.Within d p.val.2 d p.val.1)
      (fun p => jointBits d p.val.2 p.val.1) 61 0 := by
  refine ⟨?_, fun p => needsBits_joint d _ _ _ hd p.property le_rfl⟩
  rintro ⟨⟨S, K⟩, hs⟩
  rcases Nat.eq_zero_or_pos K with rfl | hk
  · exact ⟨fun _ => ⟨0, Nat.two_pow_pos _⟩, fun l r hl hr _ =>
      (no_keys l hl).trans (no_keys r hr).symm⟩
  · exact (usesBits_full d K d S le_rfl).mono_bits (full_estimate hd hk hs)

end IsolationMonitoring.SI.Front
