module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeEstimate
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangePairChecker

/-!
# Bit bounds at depth two

The checker with bit tests has a code of its reached states on `SI.Within 2 K V S`.
The cost of the window entries is at most twice the key limit times the ceiling
binary logarithm of `Nat.clog 2 V + 3`. For few sessions use the chain code for paths.
For many sessions use the ordinary array of minimum lags.

This checker is correct for SI on all of `Admissible.updateStale 2`. Thus any proposed
lower bound above the cost of its code fails on the bounded class.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front.Pair

open Staleness OnlineChecker

variable {K V S : ℕ} {l : List (Arrival ℕ ℕ)} {σ : Core ℕ ℕ}

private theorem tag_bound {vs : List ℕ} (hv : ∀ x ∈ vs, x < V) :
    ∀ b ∈ tag vs, b < Nat.clog 2 V + 2 := by
  rcases vs with _ | ⟨x,_ | ⟨y,ys⟩⟩
  · simp [tag]
  · simp [tag]
  · have h := bit_le (hv x List.mem_cons_self) (hv y (by simp))
    simp only [tag,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
      and_true]
    cases x.testBit (bit x y) <;> simp <;> omega

private theorem fits (hl : SI.Within 2 K V S l) (he : (checker ℕ ℕ 2).run l = some σ) :
    Fits 2 K (Nat.clog 2 V + 2) S (pack σ) ∧
    ∀ k, ((pack σ).window k).length = (σ.window k).length := by
  have hf := fits_run hl.1.1 hl.1.2 hl.2 he
  have h := run_spec hl.1.1 hl.1.2
  rw [he] at h
  change Inv 2 l σ at h
  have len (k : ℕ) : ((pack σ).window k).length = (σ.window k).length := by
    rw [window_pack,h.window]
    rcases versions l k with _ | ⟨x,_ | ⟨y,ys⟩⟩ <;> rfl
  refine ⟨⟨?_,hf.front⟩,len⟩
  intro k i b hb
  have hi := (List.getElem?_eq_some_iff.mp hb).1
  rw [len] at hi
  obtain ⟨hk,hi',_⟩ := hf.window (List.getElem?_eq_getElem hi)
  rw [window_pack] at hb
  refine ⟨hk,hi',tag_bound ?_ b (List.mem_of_getElem? hb)⟩
  intro x hx
  obtain ⟨_,he⟩ := List.getElem?_of_mem hx
  exact (hf.window he).2.2

/-- For `1 ≤ S ≤ K` and every `V`, the states of `pairChecker` on `SI.Within 2 K V S`
have an injective code. It uses `K*2 * Nat.clog 2 (Nat.clog 2 V+3)` bits for the tags
and at most `1807 * fewBits 2 K S` bits for the other data. -/
theorem usesBits_few (K V S : ℕ) (hs : 1 ≤ S) (hk : S ≤ K) :
    pairChecker.UsesBits (SI.Within 2 K V S)
      (K*2 * Nat.clog 2 (Nat.clog 2 V+3) + 1807 * fewBits 2 K S) := by
  obtain ⟨e,he⟩ := chain_image 2 K V S (chainLength 2 K S) (Nat.clog 2 V+2)
    (Nat.mul_pos (Nat.succ_pos _) Nat.zero_lt_two) (length_bounds 2 hs hk).1 pack
    (fun _ _ h hf => ⟨(fits h hf).1,rfl,(fits h hf).2⟩)
  apply UsesBits.mono_bits _ (chain_estimate (Nat.clog 2 V+2) le_rfl hs hk)
  refine ⟨e,fun l r hl hr h => ?_⟩
  rw [run hl.1,run hr.1] at h ⊢
  exact he l r hl hr h

/-- A bound for the array of tags and lags, including the violation flag. -/
def pairBits (K V S : ℕ) := K*2 * Nat.clog 2 (Nat.clog 2 V+3) + (S+3*K)*K + 1

/-- For all key, value and session limits, the states of `pairChecker` on
`SI.Within 2 K V S` have an injective code of at most `pairBits K V S` bits. -/
theorem usesBits (K V S : ℕ) : pairChecker.UsesBits (SI.Within 2 K V S) (pairBits K V S) := by
  let U := Nat.clog 2 V+2
  have hc : Fintype.card (Code 2 K U S) ≤ 2^pairBits K V S := by
    have hw : (U+1)^(K*2) ≤ 2^(K*2 * Nat.clog 2 (U+1)) := by
      rw [Nat.mul_comm (K*2),Nat.pow_mul 2]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _
    unfold pairBits
    rw [card_code,Nat.pow_succ,Nat.mul_two (2^_),show 2-1+1 = 2 by decide,
      show K*2+K = 3*K by omega]
    exact Nat.add_le_add (by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hw)
      (Nat.two_pow_pos _)
  rw [← Fintype.card_fin (2 ^ _)] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun s => e (encode 2 K U S s), fun l r hl hr he => ?_⟩
  rw [run hl.1,run hr.1] at he ⊢
  have he' := e.injective he
  cases h : (checker ℕ ℕ 2).run l <;> cases h' : (checker ℕ ℕ 2).run r <;> rw [h,h'] at he'
  · cases he'
  · cases he'
  · exact congrArg some (encode_inj (fits hl h).1 (fits hr h').1 he')

/-- No lower bound larger than `pairBits K V S` holds on `SI.Within 2 K V S`
for all checkers correct for SI on `Admissible.updateStale 2`. -/
theorem not_needsBits {b : ℕ} (h : pairBits K V S < b) :
    ¬ NeedsBits .si (Admissible.updateStale 2) (SI.Within 2 K V S) b :=
  fun hn => h.not_ge (hn _ monitors _ (usesBits K V S))

end IsolationMonitoring.SI.Front.Pair
