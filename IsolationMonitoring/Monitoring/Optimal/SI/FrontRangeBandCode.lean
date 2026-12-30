module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeSession

/-!
# A code for the SI front checker with groups of ranks

Keep the windows and the columns for versions and reader groups. For each pair
of keys, add one set of positions for the group numbers. Add two records per
session. The code does not need the ranks of individual sources inside a group.

For all limits, `usesBits_bands` bounds the number of bits in an injective
code of the states that the SI front checker reaches on `SI.Within d K V S`.
The value limit occurs only in the cost of the windows.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open OnlineChecker

variable {d K V S : ℕ} {l : List (Arrival ℕ ℕ)} {σ τ : Core ℕ ℕ}

/-- One code for a state before a violation. It contains the columns, the groups
of ranks and two records for each session. -/
abbrev BandState (d K V S : ℕ) := ColumnCode d K V × BandCode d K ×
  (Fin S → SessionCode d K × SessionCode d K)

private def Represents (σ : Core ℕ ℕ) (c : BandState d K V S) : Prop :=
  ∃ l, SI.Within d K V S l ∧ (checker ℕ ℕ d).run l = some σ ∧
    c.1 = columns d K V σ ∧ c.2.1 = bands d K l ∧ ∀ s x,
      (certain (band l) (c.2.2 s).1 x ∨ selectedBand (band l) (c.2.2 s).2 x) ↔
        Seen l s.val x

private theorem represents_run (hl : SI.Within d K V S l)
    (hs : (checker ℕ ℕ d).run l = some σ) : ∃ c : BandState d K V S, Represents σ c := by
  have h := run_spec hl.1.1 hl.1.2
  rw [hs] at h
  change Inv d l σ at h
  have hc (s : Fin S) := band_session (d := d) hl.1.1.writerFirst.1 h.chains hl.2 s.val
  exact ⟨(columns d K V σ,bands d K l,fun s => (hc s).choose),
    l,hl,hs,rfl,rfl,fun s => (hc s).choose_spec⟩

private theorem represents_eq {c : BandState d K V S}
    (hσ : Represents σ c) (hτ : Represents τ c) : σ = τ := by
  obtain ⟨l,hl,hs,hw,hb,hq⟩ := hσ
  obtain ⟨r,hr,ht,hw',hb',hq'⟩ := hτ
  have h := run_spec hl.1.1 hl.1.2
  have h' := run_spec hr.1.1 hr.1.2
  rw [hs] at h
  rw [ht] at h'
  change Inv d l σ at h
  change Inv d r τ at h'
  have he := bands_eq h.chains h'.chains (hb.symm.trans hb')
  rw [he] at hq
  obtain ⟨a,ha⟩ := exists_records hl hs
  apply ha.eq _ hl hr hs ht
  refine ⟨ha.1.trans (columns_encode h h' hs ht (hw.symm.trans hw')),fun s x => ?_⟩
  exact (ha.2 s x).trans ((seen_iff h s.val x).symm.trans
    ((hq s x).symm.trans ((hq' s x).trans (seen_iff h' s.val x))))

/-- Choose a code for each state of the SI front checker. Equal codes on inputs
in `SI.Within d K V S` imply equal states. The code for a violation is `none`. -/
theorem bandCode_inj (d K V S : ℕ) :
    ∃ f : Option (Core ℕ ℕ) → Option (BandState d K V S), f none = none ∧
      ∀ l r, SI.Within d K V S l → SI.Within d K V S r →
        f ((checker ℕ ℕ d).run l) = f ((checker ℕ ℕ d).run r) →
          (checker ℕ ℕ d).run l = (checker ℕ ℕ d).run r := by
  classical
  let f (σ : Core ℕ ℕ) : Option (BandState d K V S) :=
    if h : ∃ c : BandState d K V S, Represents σ c then some h.choose else none
  have spec {l σ} (hl : SI.Within d K V S l) (hs : (checker ℕ ℕ d).run l = some σ) :
      ∃ c, f σ = some c ∧ Represents σ c := by
    unfold f
    rw [dite_eq_left (represents_run hl hs)]
    exact ⟨_,rfl,(represents_run hl hs).choose_spec⟩
  refine ⟨fun o => o.bind f,rfl,fun l r hl hr he => ?_⟩
  cases hs : (checker ℕ ℕ d).run l <;> cases ht : (checker ℕ ℕ d).run r <;>
    rw [hs,ht] at he
  · obtain ⟨c,hc,_⟩ := spec hr ht
    cases he.trans hc
  · obtain ⟨c,hc,_⟩ := spec hl hs
    cases he.symm.trans hc
  · obtain ⟨c,hc,hσ⟩ := spec hl hs
    obtain ⟨u,hu,hτ⟩ := spec hr ht
    obtain rfl := Option.some.inj (hc.symm.trans (he.trans hu))
    exact congrArg some (represents_eq hσ hτ)

/-- Bits for the windows, the columns, the groups of ranks, two records per session
and the violation flag. -/
def bandBits (d K V S : ℕ) :=
  K*d * Nat.clog 2 (V+1) + K*K*(2*d+1) +
    (K*K*(3*d+1) + S*(sessionBits d K + sessionBits d K)) + 1

private theorem band_card (d K V S : ℕ) :
    Fintype.card (Option (BandState d K V S)) ≤ 2 ^ bandBits d K V S := by
  have hw : (V+1)^(K*d) ≤ 2^(K*d * Nat.clog 2 (V+1)) := by
    rw [Nat.mul_comm (K*d),Nat.pow_mul 2]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _
  have hs : Fintype.card (Fin S → SessionCode d K × SessionCode d K) ≤
      2^(S*(sessionBits d K + sessionBits d K)) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Nat.mul_comm S,
      Nat.pow_mul,Nat.pow_add]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (session_card d K) (session_card d K)) _
  unfold BandState ColumnCode BandCode bandBits
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    Nat.pow_succ,Nat.mul_two]
  refine Nat.add_le_add ?_ (Nat.two_pow_pos _)
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_add 2 (K*K*(3*d+1))]
  refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) (Nat.mul_le_mul ?_ hs)
  · simpa using hw
  · simp [← Nat.pow_mul,Nat.mul_comm]
  · simp [← Nat.pow_mul,Nat.mul_comm]

/-- For all limits the states of the SI front checker on `SI.Within d K V S` have
an injective code of at most `bandBits d K V S` bits. -/
theorem usesBits_bands (d K V S : ℕ) :
    (checker ℕ ℕ d).UsesBits (SI.Within d K V S) (bandBits d K V S) := by
  have hc := band_card d K V S
  rw [← Fintype.card_fin (2 ^ _)] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨f,_,hf⟩ := bandCode_inj d K V S
  exact ⟨fun σ => e (f σ),fun l r hl hr he => hf l r hl hr (e.injective he)⟩

end IsolationMonitoring.SI.Front
