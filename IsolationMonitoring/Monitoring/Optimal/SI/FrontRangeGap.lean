module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeOptimal

/-!
# The cost of keeping the names at depth two

A single transaction can write an arbitrary row of values. The windows of the
SI front checker retain all these values at every positive depth. Thus its code
space has at least `V^K` elements when at least one session is available.

Fix positive key and session limits, a factor and an additive constant.
For all sufficiently large value limits, the SI front checker at depth two
uses more bits than the factor times the tag code size plus the constant.
The theorem `not_needsBits_letters_two` excludes the bound from letters at
depth two for all sufficiently large value limits. Theorem `not_tightBits_two` excludes
every such comparison on all `V ≥ 2`, with any lower bound for checkers correct
for SI on `Admissible.updateStale 2`.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness OnlineChecker

variable {d K V S b : ℕ}

private def singleRow (x : Fin K → Fin V) := Rows.trace [fun k => (x k).val]

private theorem one_row (x : Fin K → Fin V) : SI.Within 1 K V 1 (singleRow x) := by
  apply Rows.within _ (by simp)
  intro r hr k
  obtain rfl := List.mem_singleton.mp hr
  exact (x k).isLt

private theorem row_spec (hd : 1 ≤ d) (x : Fin K → Fin V) :
    ∃ σ : Core ℕ ℕ, (checker ℕ ℕ d).run (singleRow x) = some σ ∧
      ∀ k : Fin K, σ.window k.val = [(x k).val] := by
  have h := (one_row x).1
  have hi := run_spec h.1 (h.2.mono hd)
  cases he : (checker ℕ ℕ d).run (singleRow x) with
  | none =>
    rw [he] at hi
    exact (hi (sat_of_fresh_one _ h.1.writerFirst.1 h.2)).elim
  | some σ =>
    rw [he] at hi
    change Inv d (singleRow x) σ at hi
    refine ⟨σ,rfl,fun k => ?_⟩
    rw [hi.window,singleRow,Rows.versions_trace,List.map_singleton]
    exact List.take_of_length_le hd

/-- At positive depth with at least one session, every injective code of the SI
front states on `SI.Within d K V S` has at least `V^K` possible code words. -/
theorem front_values_card (hd : 1 ≤ d) (hs : 1 ≤ S)
    (hh : (checker ℕ ℕ d).UsesBits (SI.Within d K V S) b) : V^K ≤ 2^b := by
  have hw (x : Fin K → Fin V) : SI.Within d K V S (singleRow x) := by
    obtain ⟨⟨ha,hf⟩,hn⟩ := one_row x
    exact ⟨⟨ha,hf.mono hd⟩,hn.mono hs le_rfl le_rfl⟩
  obtain ⟨enc,henc⟩ := hh
  let f (x : Fin K → Fin V) := enc ((checker ℕ ℕ d).run (singleRow x))
  have hi : Function.Injective f := by
    intro x y e
    have he := henc _ _ (hw x) (hw y) e
    obtain ⟨σ,hσ,hx⟩ := row_spec hd x
    obtain ⟨τ,hτ,hy⟩ := row_spec hd y
    rw [hσ,hτ] at he
    obtain rfl := Option.some.inj he
    funext k
    exact Fin.ext (List.singleton_inj.mp ((hx k).symm.trans (hy k)))
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective f hi

private theorem log_gap (u v : ℕ) :
    ∃ N, ∀ V ≥ N, u * Nat.clog 2 (Nat.clog 2 V+3) + v < Nat.clog 2 V := by
  let a := 2*(2*u+v+3)+2
  refine ⟨2^(2^a),fun V hv => ?_⟩
  let x := Nat.clog 2 V
  let y := Nat.clog 2 (x+3)
  let n := (y-1)/2
  have hy : a ≤ y := by
    have h : 2^a ≤ x := by
      have := Nat.clog_mono_right 2 hv
      rwa [Nat.clog_pow _ _ Nat.one_lt_two] at this
    have := Nat.clog_mono_right 2 (h.trans (Nat.le_add_right x 3))
    rwa [Nat.clog_pow _ _ Nat.one_lt_two] at this
  have hn : 2*u+v+3 ≤ n+1 := by unfold a at hy; unfold n; omega
  have ht : y ≤ 2*(n+1) := by unfold n; omega
  have h₁ : u*y + v + 3 ≤ (n+1)*(n+1) := by
    apply le_trans _ (Nat.mul_le_mul_right _ hn)
    have hm := Nat.mul_le_mul_left u ht
    rw [← Nat.mul_assoc,Nat.mul_comm u 2] at hm
    have hp := Nat.mul_le_mul_left (v+3) (show 1 ≤ n+1 by omega)
    rw [Nat.mul_one] at hp
    rw [Nat.add_assoc (2*u),Nat.add_mul]
    omega
  have h₂ : (n+1)*(n+1) ≤ 2^(2*n) := by
    rw [Nat.two_mul,Nat.pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self
  have h₃ : 2^(2*n) < x+3 := Nat.pow_lt_of_lt_clog (by
    change 2*n < y
    unfold a at hy
    unfold n
    omega)
  change u*y + v < x
  omega

private theorem tags_lt (K S c c' : ℕ) :
    ∃ N, ∀ V ≥ N, c * Pair.pairBits K V S + c' < Nat.clog 2 V := by
  obtain ⟨N,hN⟩ := log_gap (c*(K*2)) (c*((S+3*K)*K+1)+c')
  exact ⟨N,fun V hv => lt_of_eq_of_lt (by unfold Pair.pairBits; ring) (hN V hv)⟩

/-- At depth two with a positive key limit and any session limit, `letterBits 2 K V`
is too large for all sufficiently large `V`. It cannot be a lower bound on
`SI.Within 2 K V S` for all checkers correct for SI on `Admissible.updateStale 2`. -/
theorem not_needsBits_letters_two (hk : 1 ≤ K) (S : ℕ) :
    ∃ N, ∀ V ≥ N, ¬ NeedsBits .si (Admissible.updateStale 2)
      (SI.Within 2 K V S) (letterBits 2 K V) := by
  obtain ⟨N,hN⟩ := tags_lt K S 353 0
  refine ⟨N,fun V hv => Pair.not_needsBits ?_⟩
  have h := hN V hv
  have he := Nat.mul_le_mul (show 1 ≤ K*2 by omega) (Nat.clog_mono_right 2 (show V ≤ V+1 by omega))
  rw [Nat.one_mul] at he
  unfold letterBits
  omega

/-- For fixed positive `K` and `S` and any constants `c` and `c'`, all sufficiently
large `V` exclude a code of the SI front states on `SI.Within 2 K V S` of size
`c * Pair.pairBits K V S + c'`. The tag checker has a code of `Pair.pairBits K V S` bits. -/
theorem front_gap (hk : 1 ≤ K) (hs : 1 ≤ S) (c c' : ℕ) :
    ∃ N, ∀ V ≥ N, ¬ (checker ℕ ℕ 2).UsesBits (SI.Within 2 K V S)
      (c * Pair.pairBits K V S + c') := by
  obtain ⟨N,hN⟩ := tags_lt K S c c'
  refine ⟨N,fun V hV hh => ?_⟩
  have hv : V ≤ V^K := by
    rcases Nat.eq_zero_or_pos V with rfl | hp
    · exact Nat.zero_le _
    · simpa using Nat.pow_le_pow_right hp hk
  exact (hN V hV).not_ge (Nat.clog_le_of_le_pow
    (hv.trans (front_values_card (by decide : 1 ≤ 2) hs hh)))

/-- With fixed positive `K` and `S` and all `V ≥ 2`, the SI front checker at depth two
has no constant factor and additive constant for any lower bound on `SI.Within 2 K V S`
that applies to all SI checkers correct on `Admissible.updateStale 2`. -/
theorem not_tightBits_two (hk : 1 ≤ K) (hs : 1 ≤ S) (L : {V : ℕ // 2 ≤ V} → ℕ) (c c' : ℕ) :
    ¬ (checker ℕ ℕ 2).TightBits .si (Admissible.updateStale 2)
      (fun v : {V : ℕ // 2 ≤ V} => SI.Within 2 K v.val S) L c c' := by
  intro h
  obtain ⟨N,hN⟩ := front_gap hk hs c c'
  exact hN (max N 2) (le_max_left _ _) (h.usesBits (n := ⟨max N 2,le_max_right _ _⟩)
    Pair.monitors (Pair.usesBits K (max N 2) S))

end IsolationMonitoring.SI.Front
