module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewLive
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFewNames

/-!
# A code indexed by the live versions

Store the session rows and a layout of the window positions. Use `exists_live`
to encode the version rows. For `1 ≤ d ≤ V` and `1 ≤ S ≤ K`, the cost per position is at most
two value names and `38*K*S` bits. The bound does not count a position for each
writer outside the window.

`tightBits_live` compares the window checker with all checkers correct for CC
on `Admissible.stale d` when `1 ≤ S ≤ K`, `K*S ≤ Nat.clog 2 (V+1)` and `2 ≤ d ≤ V`.
It uses `nameBits d K V`, factor 5360 and additive term zero on the inputs there
with `NamesBelow S K V`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Few

variable {d K V S L : ℕ} {σ τ : State}

/-- Window values, session rows, a layout of live writers and two tables per key. -/
abbrev LiveCode (d K V S L : ℕ) :=
  (Slot d K → Option (Fin V)) × (Fin S × Slot d K × Option (Fin K) → Bool) ×
    Layout K d S L × (Fin K × Bool → Strips S L)

/-- The cost of the four parts of `LiveCode` and a bit for rejection. -/
def liveBits (d K V S L : ℕ) :=
  K*d * Nat.clog 2 (V+1) + S*(K*d*(K+1)) + K*d * Nat.clog 2 (2*S*L+1) +
    K*2*(2*S*(2*S)*(2*L)) + 1

private def Represents (c : LiveCode d K V S L) (σ : State) : Prop :=
  Fits d K V S σ ∧ c.1 = value V σ ∧
  (∀ s p t, c.2.1 (s,p,t) = (encode d K V S σ).2 (.inl s,p,t)) ∧
  ∀ (p q : Slot d K) (t : Option (Fin K)) x y,
    version V σ p = some x → version V σ q = some y →
    ((Sum.inr y,x,t.map Fin.val) ∈ σ.paths ↔
      Path c.2.2.1 (c.2.2.2 (t.getD p.1,t.isNone)) (p.1.val,p.2.val) (q.1.val,q.2.val))

private theorem unique_live {c : LiveCode d K V S L}
    (h : Represents c σ) (h' : Represents c τ) : σ = τ := by
  obtain ⟨hf,he,hs,hp⟩ := h
  obtain ⟨hf',he',hs',hp'⟩ := h'
  have hv := he.symm.trans he'
  have ev : @version d K V σ = @version d K V τ := by funext p; simp [version,hv]
  apply encode_inj hf hf'
  refine Prod.ext hv ?_
  funext ⟨i,p,t⟩
  cases i with
  | inl s => exact (hs s p t).symm.trans (hs' s p t)
  | inr q =>
    cases h₁ : version V σ p with
    | none => simp [encode,← ev,h₁]
    | some x =>
      cases h₂ : version V σ q with
      | none => simp [encode,index,← ev,h₂]
      | some y =>
        have eq := (hp p q t x y h₁ h₂).trans
          (hp' p q t x y (by rw [← ev,h₁]) (by rw [← ev,h₂])).symm
        simp [encode,index,← ev,h₁,h₂,eq]

private theorem live_card (d K V S L : ℕ) :
    Fintype.card (Option (LiveCode d K V S L)) ≤ 2 ^ liveBits d K V S L := by
  have pow (n m : ℕ) : n ^ m ≤ 2 ^ (m * Nat.clog 2 n) := by
    rw [Nat.mul_comm m,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _
  unfold liveBits
  rw [Fintype.card_option,Nat.pow_succ,Nat.mul_two]
  refine Nat.add_le_add ?_ (Nat.two_pow_pos _)
  simp only [LiveCode,Slot,Layout,Strips,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_option,Fintype.card_fin,Fintype.card_set,Fintype.card_bool,← Nat.pow_mul]
  rw [Nat.mul_comm (2*L),Nat.mul_comm _ (K*2)]
  simp only [Nat.pow_add]
  rw [Nat.mul_assoc (2^_) _ (2^_),Nat.mul_assoc (2^_) _ (2^_),Nat.mul_assoc (2^_) _ (2^_)]
  exact Nat.mul_le_mul (pow _ _) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (pow _ _)))

/-- For `L > 0` and `K*d ≤ S*L`, the window checker uses at most `liveBits d K V S L`
bits on `Admissible.stale d` with `NamesBelow S K V`. -/
theorem usesBits_live (d K V S L : ℕ) (hL : 0 < L) (hN : K*d ≤ S*L) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (liveBits d K V S L) := by
  refine usesBits_of_decodes Represents (live_card d K V S L) ?_ unique_live
  intro l σ hd hw hn hs
  obtain ⟨a,r,h⟩ := exists_live hd hw hn hs hL hN
  exact ⟨(value V σ,fun z => (encode d K V S σ).2 (.inl z.1,z.2),a,r),
    fits_run hw hn hs,rfl,fun _ _ _ => rfl,h⟩

/-- Assume `1 ≤ d ≤ V` and `1 ≤ S ≤ K`. On `Admissible.stale d` with
`NamesBelow S K V`, the window checker uses at most `K*d` times the sum of
two value costs and `38*K*S` bits. -/
theorem usesBits_live_few (d K V S : ℕ) (hd : 1 ≤ d) (hv : d ≤ V)
    (hs : 1 ≤ S) (hk : S ≤ K) :
    (windowChecker d).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (K*d * (2 * Nat.clog 2 (V+1) + 38*K*S)) := by
  let L := SI.Front.chainLength d K S
  obtain ⟨hl,hu⟩ := SI.Front.length_bounds d hs hk
  have hL : 0 < L := Nat.mul_pos (Nat.succ_pos _) hd
  apply (usesBits_live d K V S L hL hl).mono_bits
  have hp : K*2*(2*S*(2*S)*(2*L)) ≤ K*d * (32*K*S) := by
    calc
      _ = 16*K*S*(S*L) := by ring
      _ ≤ 16*K*S*(2*(K*d)) := Nat.mul_le_mul_left _ hu
      _ = _ := by ring
  have hr : S*(K*d*(K+1)) ≤ K*d * (2*K*S) := by
    calc
      _ ≤ S*(K*d*(2*K)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  have h₁ : Nat.clog 2 (2*S*L+1) ≤ 2+K+Nat.clog 2 (V+1) := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add,Nat.pow_add]
    refine le_trans ?_ (Nat.mul_le_mul (Nat.mul_le_mul_left (2^2)
      (show K+1 ≤ 2^K from Nat.lt_two_pow_self)) (Nat.le_pow_clog Nat.one_lt_two _))
    have := Nat.mul_le_mul_left K hv
    change S*L ≤ 2*(K*d) at hu
    rw [Nat.mul_assoc 2,Nat.mul_assoc 4,Nat.add_mul,Nat.mul_add K]
    omega
  have hm : K ≤ K*S := by simpa using Nat.mul_le_mul_left K hs
  have h₂ := Nat.mul_le_mul_left (K*d)
    (h₁.trans (show 2+K+Nat.clog 2 (V+1) ≤ 3*K*S+Nat.clog 2 (V+1) by
      rw [Nat.mul_assoc]; omega))
  have h₃ : 1 ≤ K*d*(K*S) := Nat.mul_le_mul (Nat.mul_le_mul (hs.trans hk) hd)
    (Nat.mul_le_mul (hs.trans hk) hs)
  unfold liveBits
  rw [Nat.mul_add,Nat.mul_assoc 3,Nat.mul_left_comm (K*d) 3] at h₂
  rw [Nat.mul_assoc 32,Nat.mul_left_comm (K*d) 32] at hp
  rw [Nat.mul_assoc 2,Nat.mul_left_comm (K*d) 2] at hr
  rw [Nat.mul_add (K*d) (2*_),Nat.mul_assoc 38,Nat.mul_left_comm (K*d) 38,
    Nat.mul_left_comm (K*d) 2]
  omega

/-- Fix `d ≥ 2`. For `1 ≤ S ≤ K`, `d ≤ V` and `K*S ≤ Nat.clog 2 (V+1)`, compare the
window checker with each checker correct for CC on all of `Admissible.stale d`.
Count states on inputs there with `NamesBelow S K V`. The lower bound is
`nameBits d K V`, the factor is 5360 and the additive term is zero. -/
theorem tightBits_live (d : ℕ) (hd : 2 ≤ d) :
    (windowChecker d).TightBits .cc (Admissible.stale d)
      (fun (p : {p : ℕ × ℕ × ℕ // 1 ≤ p.2.2 ∧ p.2.2 ≤ p.1 ∧ d ≤ p.2.1 ∧
          p.1*p.2.2 ≤ Nat.clog 2 (p.2.1+1)}) l =>
        Admissible.stale d l ∧ NamesBelow p.val.2.2 p.val.1 p.val.2.1 l)
      (fun p => nameBits d p.val.1 p.val.2.1) 5360 0 := by
  constructor
  · intro p
    obtain ⟨hs,hk,hv,h⟩ := p.property
    apply (usesBits_live_few d _ _ _ (by omega) hv hs hk).mono_bits
    have he := Nat.mul_le_mul_left (p.val.1*d) h
    rw [Nat.mul_add,Nat.mul_assoc 38,Nat.mul_left_comm _ 38,Nat.mul_left_comm _ 2]
    simp only [nameBits]
    omega
  · intro p
    exact needsBits_names _ _ _ _ hd p.property.2.2.1 p.property.1

end IsolationMonitoring.Optimal.CC.Window.Few
