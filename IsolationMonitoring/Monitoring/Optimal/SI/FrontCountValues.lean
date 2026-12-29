module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountJoint

/-!
# Codes from the value limit for the SI front checker

On `SI.Within d K V S`, a window of size `V` contains all versions of each key.
Its path tests determine those of the checker at depth `d`. Thus a code for the
states reached at depth `V` gives a code at depth `d`. A bound in bits gives an
injective code of reached states on the specified class.

Assume `2 ≤ d`, `2 ≤ V`, `1 ≤ M` and `V - 1 ≤ M * (d - 1)`.
For `K ≤ S`, the comparison factor is `valueFactor M * 61`.
The lower bound uses the smaller of the value and staleness limits.
For `1 ≤ C` and `K ≤ C * S`, apply the lower bound with key limit `min K S`.
The comparison factor is then `C ^ 2 * (valueFactor M * 61)`.
Both comparisons require correct SI verdicts on all of `Admissible.updateStale d`.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness OnlineChecker

variable {d K V S : ℕ} {l r : List (Arrival ℕ ℕ)} {σ τ ζ : Core ℕ ℕ}

/-- Each input in `SI.Within d K V S` also belongs to `SI.Within V K V S`. -/
theorem within_values (hl : SI.Within d K V S l) : SI.Within V K V S l := by
  refine ⟨⟨hl.1.1, ?_⟩, hl.2⟩
  intro p a hp kv hkv
  have hpl := (List.prefix_append p [a]).trans hp
  have hlen := length_versions_le (hl.1.1.of_prefix hpl).1.1 (hl.2.of_prefix hpl) kv.1
  rw [List.take_of_length_le hlen]
  exact mem_versions.mpr (writer?_ofTrace_isSome_iff.mp (hl.1.1.1.2.2 p a hp kv hkv))

private theorem all_versions (hl : SI.Within d K V S l) (h : Inv V l ζ) (k : ℕ) :
    ζ.window k = versions l k := by
  rw [h.window, List.take_of_length_le (length_versions_le hl.1.1.1.1 hl.2 k)]

private theorem target_valid_value (hl : SI.Within d K V S l) {x : TxnId} {q : Role ℕ}
    (hg : Group l q x) : q.valid V = true := by
  cases q with
  | last => rfl
  | readers => rfl
  | version k j =>
    obtain ⟨_, he, _⟩ := (show Writer l k j x from hg)
    exact decide_eq_true ((List.getElem?_eq_some_iff.mp he).1.trans_le
      (length_versions_le hl.1.1.1.1 hl.2 k))

private theorem lag_le_value (hl : SI.Within d K V S l) (hr : SI.Within d K V S r)
    (h : Inv d l σ) (h' : Inv d r τ) (hs : (checker ℕ ℕ d).run l = some σ)
    (hu : Inv V l ζ) (hu' : Inv V r ζ) {q : Role ℕ} {k i : ℕ}
    (he : σ.front q k = some i) : ∃ j, τ.front q k = some j ∧ j ≤ i := by
  have hw := (all_versions hl hu k).symm.trans (all_versions hr hu' k)
  obtain ⟨hq, _, hi⟩ := stored hs he
  rw [h.window] at hi
  have hi' := hi
  rw [hw] at hi'
  have hb : i + 1 < (ζ.window k).length := by
    rw [all_versions hl hu]
    rw [List.length_take] at hi
    omega
  have h₁ := hb
  have h₂ := hb
  rw [hu.window] at h₁
  rw [hu'.window] at h₂
  have hj : i < (versions l k).length := by rw [List.length_take] at hi; omega
  obtain ⟨w, hw₁⟩ := writer_of_get (List.getElem?_eq_getElem hj)
  rw [hw] at hj
  obtain ⟨t, hw₂⟩ := writer_of_get (List.getElem?_eq_getElem hj)
  have hp := (h.covers hw₁ hi hq).mp (by simp [Core.covers, he])
  have hv : q.valid V = true := by
    obtain ⟨_, _, hg⟩ := hp
    exact target_valid_value hl hg
  have ht := (h'.covers hw₂ hi' hq).mpr
    ((hu'.covers hw₂ h₂ hv).mp ((hu.covers hw₁ h₁ hv).mpr hp))
  cases e : τ.front q k with
  | none => simp [Core.covers, e] at ht
  | some j => exact ⟨j, rfl, by simpa [Core.covers, e] using ht⟩

private theorem eq_of_value_inv (hl : SI.Within d K V S l) (hr : SI.Within d K V S r)
    (hu : Inv V l ζ) (hu' : Inv V r ζ)
    (hs : (checker ℕ ℕ d).run l = some σ) (ht : (checker ℕ ℕ d).run r = some τ) :
    σ = τ := by
  have h := run_spec hl.1.1 hl.1.2
  have h' := run_spec hr.1.1 hr.1.2
  rw [hs] at h
  rw [ht] at h'
  change Inv d l σ at h
  change Inv d r τ at h'
  refine Core.ext (funext fun k => ?_) ?_
  · rw [h.window, h'.window, ← all_versions hl hu, ← all_versions hr hu']
  funext q k
  cases e : σ.front q k with
  | none =>
    cases e' : τ.front q k with
    | none => rfl
    | some j =>
      obtain ⟨i, hi, _⟩ := lag_le_value hr hl h' h ht hu' hu e'
      rw [e] at hi
      contradiction
  | some i =>
    obtain ⟨j, hj, hji⟩ := lag_le_value hl hr h h' hs hu hu' e
    obtain ⟨t, ht, htj⟩ := lag_le_value hr hl h' h ht hu' hu hj
    rw [e] at ht
    obtain rfl := Option.some.inj ht
    rw [hj, Nat.le_antisymm htj hji]

private theorem accepted_iff (hl : SI.Within d K V S l) :
    ((checker ℕ ℕ d).run l).isSome ↔ ofTrace l ⊨ .si :=
  monitors_updateStale d l hl.1

/-- On the bounded class, equality at depth `V` implies equality at depth `d`. -/
theorem run_eq_of_value_eq (hl : SI.Within d K V S l) (hr : SI.Within d K V S r)
    (he : (checker ℕ ℕ V).run l = (checker ℕ ℕ V).run r) :
    (checker ℕ ℕ d).run l = (checker ℕ ℕ d).run r := by
  have h₁ := (accepted_iff hl).trans (accepted_iff (within_values hl)).symm
  have h₂ := (accepted_iff hr).trans (accepted_iff (within_values hr)).symm
  rw [he] at h₁
  cases hs : (checker ℕ ℕ d).run l <;> cases ht : (checker ℕ ℕ d).run r <;>
    rw [hs] at h₁ <;> rw [ht] at h₂
  · simp [← h₁] at h₂
  · simp [← h₂] at h₁
  · have hv := (within_values hl).1
    have hv' := (within_values hr).1
    have hu := run_spec hv.1 hv.2
    have hu' := run_spec hv'.1 hv'.2
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (h₂.mp rfl)
    rw [he, hz] at hu
    rw [hz] at hu'
    exact congrArg some (eq_of_value_inv (ζ := z) hl hr hu hu' hs ht)

/-- The full code at the value limit gives a bound on the states at any depth. -/
theorem usesBits_values (d K V S : ℕ) :
    (checker ℕ ℕ d).UsesBits (SI.Within d K V S) (fullBits V K V S) := by
  classical
  let c := checker ℕ ℕ d
  let rep (s : c.State) :=
    if h : ∃ l, SI.Within d K V S l ∧ c.run l = s then h.choose else []
  have spec (l) (hl : SI.Within d K V S l) :
      SI.Within d K V S (rep (c.run l)) ∧ c.run (rep (c.run l)) = c.run l := by
    unfold rep
    split
    next h => exact h.choose_spec
    next h => exact (h ⟨l, hl, rfl⟩).elim
  obtain ⟨f, hf⟩ := usesBits_full V K V S le_rfl
  refine ⟨fun s => f ((checker ℕ ℕ V).run (rep s)), fun l r hl hr he => ?_⟩
  obtain ⟨h₁, e₁⟩ := spec l hl
  obtain ⟨h₂, e₂⟩ := spec r hr
  exact e₁.symm.trans ((run_eq_of_value_eq h₁ h₂
    (hf _ _ (within_values h₁) (within_values h₂) he)).trans e₂)

/-- Assume `2 ≤ d`, `2 ≤ V` and `K ≤ S`. On `SI.Within d K V S`, the lower bound
uses depth `min d V`. It applies to every SI checker correct on all of
`Admissible.updateStale d`. -/
theorem needsBits_values (d K V S : ℕ) (hd : 2 ≤ d) (hv : 2 ≤ V) (hs : K ≤ S) :
    NeedsBits .si (Admissible.updateStale d) (SI.Within d K V S)
      (jointBits (min d V) K S) := by
  intro C hc b hb
  have ha : ∀ l : List (Arrival ℕ ℕ), Admissible.updateStale (min d V) l →
      Admissible.updateStale d l := fun _ h => ⟨h.1, h.2.mono (min_le_left _ _)⟩
  exact needsBits_joint _ _ _ _ (le_min hd hv) hs (min_le_right _ _) C (hc.mono ha)
    b (hb.mono fun l h => ⟨ha l h.1, h.2⟩)

private theorem clog_factor {a b M : ℕ} (h : b ≤ M*a) :
    Nat.clog 2 b ≤ Nat.clog 2 M + Nat.clog 2 a := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_add]
  exact h.trans (Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _)
    (Nat.le_pow_clog Nat.one_lt_two _))

private theorem times_log {m a b : ℕ} (ha : 1 ≤ a) (h : b ≤ m+a) :
    b ≤ (m+1)*a := by
  rw [Nat.add_mul, Nat.one_mul]
  have hm := Nat.mul_le_mul_left m ha
  rw [Nat.mul_one] at hm
  omega

/-- The factor for the size of the full code when the number of values increases. -/
def valueFactor (M : ℕ) : ℕ := M * (Nat.clog 2 M + 1)

private theorem full_scale {M : ℕ} (hm : 1 ≤ M) (hd : 2 ≤ d) (hk : 1 ≤ K)
    (hv : V - 1 ≤ M * (d - 1)) :
    fullBits V K V S ≤ valueFactor M * fullBits d K d S := by
  have hu : V ≤ M*d := by
    have h := Nat.mul_le_mul_left M (show d - 1 + 1 ≤ d by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    omega
  have hw : Nat.clog 2 (V+1) ≤ (Nat.clog 2 M + 1) * Nat.clog 2 (d+1) := by
    apply times_log (le_trans (Nat.log_pos Nat.one_lt_two (by omega)) (Nat.log_le_clog _ _))
    apply clog_factor
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hp : M ≤ valueFactor M := by
    unfold valueFactor
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have ht : sessionBits V K ≤ valueFactor M * sessionBits d K := by
    have hb : K * (K * (V-1)) + 1 ≤ M * (K * (K * (d-1)) + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm M K, Nat.mul_left_comm M K]
      exact Nat.add_le_add (Nat.mul_le_mul_left K (Nat.mul_le_mul_left K hv)) hm
    have hl := clog_factor hb
    have hc : 1 ≤ sessionBits d K := hk.trans (Nat.le_add_right _ _)
    have h : sessionBits V K ≤ (Nat.clog 2 M + 1) * sessionBits d K := by
      apply times_log hc
      unfold sessionBits
      omega
    have h' := Nat.mul_le_mul_right (Nat.clog 2 M + 1) hm
    rw [Nat.one_mul] at h'
    exact h.trans (Nat.mul_le_mul_right _ h')
  unfold fullBits
  rw [Nat.mul_add (valueFactor M), Nat.mul_add (valueFactor M),
    Nat.mul_add (valueFactor M), Nat.mul_one]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) (hm.trans hp)
  · exact (Nat.mul_le_mul (Nat.mul_le_mul_left K hu) hw).trans
      (le_of_eq (by unfold valueFactor; ring))
  · rw [Nat.mul_left_comm (valueFactor M)]
    apply Nat.mul_le_mul_left
    apply le_trans _ (Nat.mul_le_mul_right _ hp)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm M 2]
    omega
  · rw [Nat.mul_left_comm (valueFactor M)]
    exact Nat.mul_le_mul_left _ ht

/-- The bound with a constant that depends only on the ratio limit `M`. -/
theorem usesBits_ratio (M d K V S : ℕ) (hm : 1 ≤ M) (hd : 2 ≤ d) (hv : 2 ≤ V)
    (h : V - 1 ≤ M * (d - 1)) (hs : K ≤ S) :
    (checker ℕ ℕ d).UsesBits (SI.Within d K V S)
      (valueFactor M * 61 * jointBits (min d V) K S) := by
  rcases Nat.eq_zero_or_pos K with rfl | hk
  · exact ⟨fun _ => ⟨0, Nat.two_pow_pos _⟩, fun l r hl hr _ =>
      (no_keys l hl).trans (no_keys r hr).symm⟩
  have hr : V - 1 ≤ M * (min d V - 1) := by
    rcases le_total d V with hle | hle
    · rwa [min_eq_left hle]
    · rw [min_eq_right hle]
      simpa using Nat.mul_le_mul_right (V - 1) hm
  apply (usesBits_values d K V S).mono_bits
  rw [Nat.mul_assoc]
  exact (full_scale hm (le_min hd hv) hk hr).trans
    (Nat.mul_le_mul_left _ (full_estimate (le_min hd hv) hk hs))

/-- Assume `1 ≤ M`, `2 ≤ d`, `2 ≤ V` and `V - 1 ≤ M * (d - 1)`.
For `K ≤ S`, the factor on `SI.Within d K V S` is `valueFactor M * 61`.
The additive term is zero. Compare with each SI checker correct on all of
`Admissible.updateStale d`. -/
theorem tightBits_ratio (M d V : ℕ) (hm : 1 ≤ M) (hd : 2 ≤ d) (hv : 2 ≤ V)
    (h : V - 1 ≤ M * (d - 1)) :
    (checker ℕ ℕ d).TightBits .si (Admissible.updateStale d)
      (fun p : {p : ℕ × ℕ // p.2 ≤ p.1} => SI.Within d p.val.2 V p.val.1)
      (fun p => jointBits (min d V) p.val.2 p.val.1) (valueFactor M * 61) 0 :=
  ⟨fun p => usesBits_ratio M d _ V _ hm hd hv h p.property,
    fun p => needsBits_values _ _ _ _ hd hv p.property⟩

private theorem scale_keys {C k : ℕ} (hc : 1 ≤ C) (hk : 1 ≤ k) (hv : 2 ≤ V)
    (h : K ≤ C * k) :
    fullBits V K V S ≤ C ^ 2 * fullBits V k V S := by
  have hc' : C ≤ C ^ 2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left C hc
  have hc'' : 1 ≤ C ^ 2 := hc.trans hc'
  have h₁ := h.trans (Nat.mul_le_mul_right k hc')
  have h₂ : K * K ≤ C ^ 2 * (k * k) := (Nat.mul_le_mul h h).trans (le_of_eq (by ring))
  have h₃ : sessionBits V K ≤ C ^ 2 * sessionBits V k := by
    let a := k * (k * (V - 1)) + 1
    have hp : K * (K * (V - 1)) + 1 ≤ C ^ 2 * a := by
      unfold a
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc K, ← Nat.mul_assoc k, ← Nat.mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ h₂) hc''
    have ha : 1 ≤ Nat.clog 2 a := by
      have hb : 1 ≤ k * (k * (V - 1)) :=
        Nat.mul_le_mul hk (Nat.mul_le_mul hk (show 1 ≤ V - 1 by omega))
      exact le_trans (Nat.log_pos Nat.one_lt_two (Nat.succ_le_succ hb)) (Nat.log_le_clog _ _)
    have hm : Nat.clog 2 (C ^ 2) + 1 ≤ C ^ 2 := by
      have hq : C ^ 2 ≤ 2 ^ (C ^ 2 - 1) := by
        have hz : C ^ 2 - 1 < 2 ^ (C ^ 2 - 1) := Nat.lt_two_pow_self
        omega
      have := Nat.clog_le_of_le_pow hq
      omega
    unfold sessionBits
    rw [Nat.mul_add]
    exact Nat.add_le_add h₁ ((times_log ha (clog_factor hp)).trans (Nat.mul_le_mul_right _ hm))
  unfold fullBits
  rw [Nat.mul_add (C ^ 2), Nat.mul_add (C ^ 2), Nat.mul_add (C ^ 2), Nat.mul_one]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) hc''
  · simpa only [Nat.mul_assoc] using
      Nat.mul_le_mul_right (Nat.clog 2 (V+1)) (Nat.mul_le_mul_right V h₁)
  · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (2*V+1) h₂
  · rw [Nat.mul_left_comm (C ^ 2)]
    exact Nat.mul_le_mul_left _ h₃

/-- For `2 ≤ d`, `2 ≤ V` and any key and session limits, apply the lower bound
with depth `min d V` and key limit `min K S`. A session can access several keys.
The bound on `SI.Within d K V S` applies to each SI checker correct on all of
`Admissible.updateStale d`. -/
theorem needsBits_min (d K V S : ℕ) (hd : 2 ≤ d) (hv : 2 ≤ V) :
    NeedsBits .si (Admissible.updateStale d) (SI.Within d K V S)
      (jointBits (min d V) (min K S) S) :=
  (needsBits_values _ _ _ _ hd hv (min_le_right K S)).mono
    fun _ h => ⟨h.1, h.2.mono le_rfl (min_le_left K S) le_rfl⟩

/-- Assume `1 ≤ C`, `1 ≤ M`, `2 ≤ d`, `2 ≤ V` and `V - 1 ≤ M * (d - 1)`.
For `K ≤ C * S`, the factor on `SI.Within d K V S` is `C ^ 2 * (valueFactor M * 61)`.
The additive term is zero. Compare with each SI checker correct on all of
`Admissible.updateStale d`. -/
theorem tightBits_proportional (C M d V : ℕ) (hc : 1 ≤ C) (hm : 1 ≤ M)
    (hd : 2 ≤ d) (hv : 2 ≤ V) (h : V - 1 ≤ M * (d - 1)) :
    (checker ℕ ℕ d).TightBits .si (Admissible.updateStale d)
      (fun p : {p : ℕ × ℕ // p.2 ≤ C * p.1} => SI.Within d p.val.2 V p.val.1)
      (fun p => jointBits (min d V) (min p.val.2 p.val.1) p.val.1)
      (C ^ 2 * (valueFactor M * 61)) 0 := by
  refine ⟨?_, fun p => needsBits_min _ _ _ _ hd hv⟩
  rintro ⟨⟨S,K⟩, hs⟩
  change K ≤ C * S at hs
  rcases Nat.eq_zero_or_pos K with rfl | hk
  · exact ⟨fun _ => ⟨0, Nat.two_pow_pos _⟩, fun l r hl hr _ =>
      (no_keys l hl).trans (no_keys r hr).symm⟩
  have hs' : 1 ≤ S := by
    by_contra! he
    obtain rfl : S = 0 := by omega
    simp at hs
    omega
  have hK : K ≤ C * min K S := by
    rcases le_total K S with hle | hle
    · rw [min_eq_left hle]
      simpa using Nat.mul_le_mul_right K hc
    · rwa [min_eq_right hle]
  have hr : V - 1 ≤ M * (min d V - 1) := by
    rcases le_total d V with hle | hle
    · rwa [min_eq_left hle]
    · rw [min_eq_right hle]
      simpa using Nat.mul_le_mul_right (V - 1) hm
  apply (usesBits_values d K V S).mono_bits
  change _ ≤ C ^ 2 * (valueFactor M * 61) * jointBits (min d V) (min K S) S + 0
  rw [Nat.add_zero, Nat.mul_assoc (C ^ 2), Nat.mul_assoc (valueFactor M)]
  have hk' := le_min hk hs'
  exact (scale_keys hc hk' hv hK).trans (Nat.mul_le_mul_left _
    ((full_scale hm (le_min hd hv) hk' hr).trans (Nat.mul_le_mul_left _
      (full_estimate (le_min hd hv) hk' (min_le_right K S)))))

end IsolationMonitoring.SI.Front
