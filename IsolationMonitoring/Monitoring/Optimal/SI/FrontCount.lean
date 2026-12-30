module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountCode
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontTight

/-!
# A bound for the SI front checker in keys, sessions and staleness

The inputs in `SI.Within d K V S` have no blind overwrite, staleness at most `d` and
bounded names. A bound of `b` bits gives an injective code for the reached states.
The checker itself uses two finite maps. The code shares one table of ranks among
the sessions. One session uses at most `K + Nat.clog 2 (K * (K * (d - 1)) + 1)` bits.

For `K ≤ S` and `2 ≤ d ≤ V`, take the larger of the lower bounds from subsets of keys
and from snapshots. The bound applies at each level from CC through SER.
Each checker must be correct at its level on all of `Admissible.updateStale d`.
For `K ≤ M`, the SI code uses at most three times this bound plus `countExtra d M V` bits.
If `countExtra d K V ≤ (S - 1) * sessionRate d K`, the factor is four with no additive term.

The rate lies between the maximum and the sum of `K` and `Nat.log 2 d` for positive
key and staleness limits. Assume `1 ≤ c`, `8 * c ≤ K`, `8 * c ≤ Nat.log 2 d` and
`countExtra d K V < S - 1`. Then `not_needsBits_scaled` excludes
`K * ((S - 1) * Nat.log 2 d) / c` as a lower bound for SI.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open OnlineChecker

/-- One bit per key and space for a source and a key, with a case for no source. -/
def sessionBits (d K : ℕ) : ℕ :=
  K + Nat.clog 2 (K * (K * (d - 1)) + 1)

/-- The code for the windows, version and reader roles, violation flag and ranks. -/
def tableBits (d K V : ℕ) : ℕ :=
  K * d * Nat.clog 2 (V + 1) + (K * d + K) * K * Nat.clog 2 d + 1 +
    K * (K * (d - 1)) * Nat.clog 2 (K * (d - 1) + 1)

/-- The number of codes for one session is at most `2 ^ sessionBits d K`. -/
theorem session_card (d K : ℕ) : Fintype.card (SessionCode d K) ≤ 2 ^ sessionBits d K := by
  let N := K * (d - 1)
  have h : K * N + 1 ≤ 2 ^ Nat.clog 2 (K * N + 1) := Nat.le_pow_clog Nat.one_lt_two _
  rw [sessionBits, Nat.pow_add]
  apply le_trans _ (Nat.mul_le_mul_left (2 ^ K) h)
  simp only [SessionCode, Source, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_bool]
  change N * (K * 2 ^ K) + 1 ≤ _
  rw [Nat.mul_add, Nat.mul_one]
  refine Nat.add_le_add ?_ (Nat.two_pow_pos _)
  exact le_of_eq (by ring)

private theorem count_card (d K V S : ℕ) :
    Fintype.card (CountCode d K V S) ≤ 2 ^ (tableBits d K V + S * sessionBits d K) := by
  let W := K * d * Nat.clog 2 (V + 1) + (K * d + K) * K * Nat.clog 2 d + 1
  let N := K * (d - 1)
  have hwin : Fintype.card (Code d K V 0) ≤ 2 ^ W := by
    have h₁ : (V + 1) ^ (K * d) ≤ 2 ^ (K * d * Nat.clog 2 (V + 1)) := by
      rw [Nat.mul_comm (K * d), Nat.pow_mul 2]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _
    have h₂ : (d - 1 + 1) ^ ((K * d + K) * K) ≤ 2 ^ ((K * d + K) * K * Nat.clog 2 d) := by
      rw [Nat.mul_comm ((K * d + K) * K), Nat.pow_mul 2]
      apply Nat.pow_le_pow_left
      have := Nat.le_pow_clog Nat.one_lt_two d
      have := Nat.two_pow_pos (Nat.clog 2 d)
      omega
    rw [card_code, Nat.zero_add]
    unfold W
    rw [Nat.pow_succ, Nat.pow_add]
    have := Nat.mul_le_mul h₁ h₂
    have := Nat.mul_pos (Nat.two_pow_pos (K * d * Nat.clog 2 (V + 1)))
      (Nat.two_pow_pos ((K * d + K) * K * Nat.clog 2 d))
    omega
  have hr : Fintype.card (Fin K → Source d K → Fin (N + 1)) ≤
      2 ^ (K * N * Nat.clog 2 (N + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hn : Fintype.card (Source d K) = N := by simp [Source, N]
    rw [hn, ← Nat.pow_mul, Nat.mul_comm N K, Nat.mul_comm (K * N), Nat.pow_mul 2]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _
  have hs : Fintype.card (Fin S → SessionCode d K) ≤ 2 ^ (S * sessionBits d K) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.mul_comm S, Nat.pow_mul]
    exact Nat.pow_le_pow_left (session_card d K) _
  unfold CountCode
  rw [Fintype.card_prod, Fintype.card_prod, tableBits, Nat.add_assoc, Nat.pow_add,
    Nat.pow_add 2 (K * (K * (d - 1)) * _)]
  exact Nat.mul_le_mul hwin (Nat.mul_le_mul hr hs)

/-- On the bounded class the code uses one set of tables and one code per session. -/
theorem usesBits_count (d K V S : ℕ) :
    (checker ℕ ℕ d).UsesBits (SI.Within d K V S) (tableBits d K V + S * sessionBits d K) := by
  have h := count_card d K V S
  rw [← Fintype.card_fin (2 ^ _)] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  obtain ⟨f, hf⟩ := countCode_inj d K V S
  exact ⟨fun σ => e (f σ), fun l r hl hr he => hf l r hl hr (e.injective he)⟩

/-- Assume `sessionBits d K < K * Nat.log 2 d` and `tableBits d K V + sessionBits d K < S - 1`.
The product `K * ((S - 1) * Nat.log 2 d)` gives no lower bound on `SI.Within d K V S`
for all SI checkers correct on `Admissible.updateStale d`. -/
theorem not_needsBits_product (d K V S : ℕ) (h : sessionBits d K < K * Nat.log 2 d)
    (hs : tableBits d K V + sessionBits d K < S - 1) :
    ¬ NeedsBits .si (Admissible.updateStale d) (SI.Within d K V S)
      (K * ((S - 1) * Nat.log 2 d)) := by
  intro hc
  have hu := hc _ (monitors_updateStale d) _ (usesBits_count d K V S)
  rw [Nat.mul_left_comm K] at hu
  have hl := Nat.mul_le_mul_left (S - 1) (show sessionBits d K + 1 ≤ K * Nat.log 2 d from h)
  rw [Nat.mul_add, Nat.mul_one] at hl
  have he := Nat.mul_le_mul_right (sessionBits d K) (show S ≤ S - 1 + 1 by omega)
  rw [Nat.add_mul, Nat.one_mul] at he
  omega

/-- Bits per session after the first, from subsets of keys and snapshots. -/
def sessionRate (d K : ℕ) : ℕ := max K (Nat.log 2 (K * (d - 1) + 1))

/-- For positive limits the rate has the order of the sum of the key limit and
the binary logarithm of the staleness limit. -/
theorem sessionRate_bounds {d K : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ K) :
    max K (Nat.log 2 d) ≤ sessionRate d K ∧ sessionRate d K ≤ K + Nat.log 2 d := by
  have he : d ≤ K * (d - 1) + 1 := by
    have := Nat.mul_le_mul_right (d - 1) hk
    rw [Nat.one_mul] at this
    omega
  have hu : K * (d - 1) + 1 ≤ 2 ^ K * d := by
    apply le_trans _ (Nat.mul_le_mul_right d (Nat.lt_two_pow_self (n := K)).le)
    have := Nat.mul_le_mul_left K (show d - 1 + 1 ≤ d by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  refine ⟨max_le_max le_rfl (Nat.log_mono_right he), max_le (Nat.le_add_right _ _) ?_⟩
  apply Nat.le_of_lt_succ
  apply Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _)
  rw [← Nat.add_succ, Nat.pow_add]
  exact hu.trans_lt (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_pow_succ_log_self Nat.one_lt_two d) (Nat.two_pow_pos _))

/-- Assume `2 ≤ d ≤ V` and `K ≤ S`. The lower bound on `SI.Within d K V S` is
`(S - 1) * sessionRate d K` bits for each level from CC through SER.
The checker must be correct at that level on all of `Admissible.updateStale d`. -/
theorem needsBits_count {I : Level} {d K V S : ℕ} (hi : Level.cc ≤ I)
    (hd : 2 ≤ d) (hs : K ≤ S) (hv : d ≤ V) :
    NeedsBits I (Admissible.updateStale d) (SI.Within d K V S)
      ((S - 1) * sessionRate d K) := by
  intro C hc b hb
  cases K with
  | zero => simp [sessionRate]
  | succ k =>
    let n := (k + 1) * (d - 1) + 1
    have h₁ := Optimal.LowerBound.needsBits_subsets hi hd hs (hd.trans hv) C hc b hb
    have h₂ : (S - 1) * Nat.log 2 n ≤ b := by
      apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
      rw [Nat.mul_comm (S - 1), Nat.pow_mul]
      exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)) _).trans
        (Optimal.LowerBound.snapshots_le_two_pow hi (Nat.succ_pos k) (by omega) hv hc hb)
    rw [Nat.mul_comm] at h₁
    change (S - 1) * max (k + 1) (Nat.log 2 n) ≤ b
    rcases le_total (k + 1) (Nat.log 2 n) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]

/-- The cost of a session in the shared code is at most three times the rate. -/
theorem sessionBits_le (d K : ℕ) : sessionBits d K ≤ 3 * sessionRate d K := by
  cases K with
  | zero => simp [sessionBits, sessionRate]
  | succ k =>
    let n := (k + 1) * (d - 1) + 1
    have hk : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have h : Nat.clog 2 ((k + 1) * ((k + 1) * (d - 1)) + 1) ≤ k + (Nat.log 2 n + 1) := by
      apply Nat.clog_le_of_le_pow
      rw [Nat.pow_add]
      apply le_trans _ (Nat.mul_le_mul hk (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le)
      unfold n
      rw [Nat.mul_add (k + 1) _ 1, Nat.mul_one]
      omega
    change k + 1 + _ ≤ 3 * max (k + 1) (Nat.log 2 n)
    omega

/-- The shared tables and a code for the first session. -/
def countExtra (d K V : ℕ) : ℕ := tableBits d K V + sessionBits d K

private theorem countExtra_mono {K M : ℕ} (d V : ℕ) (h : K ≤ M) :
    countExtra d K V ≤ countExtra d M V := by
  have hk := Nat.mul_le_mul_right d h
  have hn := Nat.mul_le_mul_right (d - 1) h
  have hr := Nat.mul_le_mul h hn
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right ?_ _)
    (Nat.mul_le_mul hr (Nat.clog_mono_right _ (Nat.add_le_add_right hn _))))
    (Nat.add_le_add h (Nat.clog_mono_right _ (Nat.add_le_add_right hr _)))
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hk)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.add_le_add hk h) h))

/-- The bound with three times the rate and a term independent of the session limit. -/
theorem usesBits_rate (d K V S : ℕ) :
    (checker ℕ ℕ d).UsesBits (SI.Within d K V S)
      (3 * ((S - 1) * sessionRate d K) + countExtra d K V) := by
  apply (usesBits_count d K V S).mono_bits
  have h := Nat.mul_le_mul_right (sessionBits d K) (show S ≤ S - 1 + 1 by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  have h' := Nat.mul_le_mul_left (S - 1) (sessionBits_le d K)
  rw [Nat.mul_left_comm] at h'
  unfold countExtra
  omega

/-- Assume `1 ≤ c`, `8 * c ≤ K`, `8 * c ≤ Nat.log 2 d` and `countExtra d K V < S - 1`.
Here `S` is the session limit. The product `K * ((S - 1) * Nat.log 2 d) / c` fails
as a lower bound on `SI.Within d K V S` for SI checkers correct on `Admissible.updateStale d`. -/
theorem not_needsBits_scaled {c d K V S : ℕ} (hc : 1 ≤ c) (hk : 8 * c ≤ K)
    (hd : 8 * c ≤ Nat.log 2 d) (hs : countExtra d K V < S - 1) :
    ¬ NeedsBits .si (Admissible.updateStale d) (SI.Within d K V S)
      (K * ((S - 1) * Nat.log 2 d) / c) := by
  have hd' : 1 ≤ d := by
    by_contra! h
    obtain rfl : d = 0 := by omega
    simp at hd
    omega
  have hk' : 1 ≤ K := by omega
  have hu : 4*c * sessionRate d K ≤ K * Nat.log 2 d := by
    have hl := Nat.mul_le_mul_left (4*c) (sessionRate_bounds hd' hk').2
    rw [Nat.mul_add] at hl
    have h₁ := Nat.mul_le_mul_left K hd
    have h₂ := Nat.mul_le_mul_right (Nat.log 2 d) hk
    rw [Nat.mul_comm K (8*c), Nat.mul_assoc 8] at h₁
    rw [Nat.mul_assoc 8] at h₂
    rw [Nat.mul_assoc 4, Nat.mul_assoc 4, Nat.mul_assoc 4] at hl
    rw [Nat.mul_assoc 4]
    omega
  have hdiv : 4 * ((S - 1) * sessionRate d K) ≤ K * ((S - 1) * Nat.log 2 d) / c := by
    apply (Nat.le_div_iff_mul_le hc).mpr
    calc
      _ = (S - 1) * (4*c * sessionRate d K) := by ring
      _ ≤ (S - 1) * (K * Nat.log 2 d) := Nat.mul_le_mul_left _ hu
      _ = _ := Nat.mul_left_comm _ _ _
  have hpos : 1 ≤ sessionRate d K := hk'.trans (le_max_left _ _)
  have hh := Nat.mul_le_mul_left (S - 1) hpos
  rw [Nat.mul_one] at hh
  intro hn
  have := hn _ (monitors_updateStale d) _ (usesBits_rate d K V S)
  omega

/-- For `2 ≤ d ≤ V` and pairs with `K ≤ S` and `K ≤ M`, the factor is three.
The lower bound applies to each SI checker correct on all of `Admissible.updateStale d`. -/
theorem tightBits_count (d M V : ℕ) (hd : 2 ≤ d) (hv : d ≤ V) :
    (checker ℕ ℕ d).TightBits .si (Admissible.updateStale d)
      (fun p : Limits M => SI.Within d p.val.2 V p.val.1)
      (fun p => (p.val.1 - 1) * sessionRate d p.val.2) 3 (countExtra d M V) := by
  refine ⟨?_, fun p => needsBits_count (by decide : Level.cc ≤ .si) hd p.property.1 hv⟩
  rintro ⟨⟨S, K⟩, _, hk⟩
  exact (usesBits_rate d K V S).mono_bits (Nat.add_le_add_left (countExtra_mono d V hk) _)

/-- Assume `2 ≤ d ≤ V`, `K ≤ S` and `countExtra d K V ≤ (S - 1) * sessionRate d K`.
The factor on `SI.Within d K V S` is four. There is no additive term or fixed upper
limit on `K`. Compare with each SI checker correct on all of `Admissible.updateStale d`. -/
theorem tightBits_count_large (d V : ℕ) (hd : 2 ≤ d) (hv : d ≤ V) :
    (checker ℕ ℕ d).TightBits .si (Admissible.updateStale d)
      (fun p : {p : ℕ × ℕ // p.2 ≤ p.1 ∧ countExtra d p.2 V ≤ (p.1 - 1) * sessionRate d p.2} =>
        SI.Within d p.val.2 V p.val.1)
      (fun p => (p.val.1 - 1) * sessionRate d p.val.2) 4 0 := by
  refine ⟨?_, fun p => needsBits_count (by decide : Level.cc ≤ .si) hd p.property.1 hv⟩
  rintro ⟨⟨S, K⟩, _, hk⟩
  apply (usesBits_rate d K V S).mono_bits
  change countExtra d K V ≤ (S - 1) * sessionRate d K at hk
  change _ ≤ 4 * ((S - 1) * sessionRate d K) + 0
  omega

end IsolationMonitoring.SI.Front
