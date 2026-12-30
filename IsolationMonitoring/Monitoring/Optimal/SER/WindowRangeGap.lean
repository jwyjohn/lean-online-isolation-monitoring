module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowCorrect
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangePair
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontBits
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeGap

/-!
# The cost of value names in the SER window at depth two

One transaction writes a row of values. At each positive depth, the slots at
lag zero determine the row. Thus a code of the reached states needs at least
`V^K` code words when the session limit is positive.

Fix positive key and session limits and constants `c` and `c'`. At depth two,
for all sufficiently large value limits, the SER window checker needs more
than `c * pairBits K V S + c'` bits. The SER checker with bit tests uses at most
`pairBits K V S` bits. Thus no such constants give a tight bound for the window
checker over all value limits of at least two. The comparison covers SER
checkers correct on all of `Admissible.updateStale 2`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open History Staleness OnlineChecker
open SI.Front (letterBits)
open SI.Front.Pair (pairBits)

variable {d K V S b : ℕ}

/-- At positive depth with a positive session limit, each code of the SER window
states on `SI.Within d K V S` has at least `V^K` possible code words. -/
theorem front_values_card (hd : 1 ≤ d) (hs : 1 ≤ S)
    (hh : (checker d).UsesBits (SI.Within d K V S) b) : V^K ≤ 2^b := by
  let row (x : Fin K → Fin V) := SI.Front.Rows.trace [fun k => (x k).val]
  have one (x : Fin K → Fin V) : SI.Within 1 K V 1 (row x) := by
    apply SI.Front.Rows.within _ (by simp)
    intro r hr k
    obtain rfl := List.mem_singleton.mp hr
    exact (x k).isLt
  have hw (x : Fin K → Fin V) : SI.Within d K V S (row x) := by
    obtain ⟨⟨ha,hf⟩,hn⟩ := one x
    exact ⟨⟨ha,hf.mono hd⟩,hn.mono hs le_rfl le_rfl⟩
  obtain ⟨enc,henc⟩ := hh
  let f (x : Fin K → Fin V) := enc ((checker d).run (row x))
  have inj : Function.Injective f := by
    intro x y e
    have he := henc _ _ (hw x) (hw y) e
    have ha : ((checker d).run (row x) : Option State).isSome :=
      (monitors d _ (hw x).1).mpr
        (sat_of_fresh_one .ser (one x).1.1.writerFirst.1 (one x).1.2)
    obtain ⟨σ,hσ⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨_,hx⟩ := inv_run (hw x).1 hσ
    obtain ⟨_,hy⟩ := inv_run (hw y).1 (he.symm.trans hσ)
    funext k
    have hslot : ((k.val,(x k).val),0) ∈ σ.slots := (hx.slots _ _).mpr ⟨hd,by
      change (versions (row x) k.val)[0]? = some (x k).val
      simp [row,SI.Front.Rows.versions_trace]⟩
    have hval : (versions (row y) k.val)[0]? = some (x k).val := ((hy.slots _ _).mp hslot).2
    apply Fin.ext
    simpa [row,SI.Front.Rows.versions_trace] using hval.symm
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective f inj

/-- On `SI.Within 2 K V S` no bound above `pairBits K V S` holds for every SER
checker correct on `Admissible.updateStale 2`. -/
theorem Pair.not_needsBits (h : pairBits K V S < b) :
    ¬ NeedsBits .ser (Admissible.updateStale 2) (SI.Within 2 K V S) b :=
  fun hn => h.not_ge (hn _ Pair.monitors _ (Pair.usesBits K V S))

-- The SI gap and the SI array code imply a bound on the cost of value names.
-- Use one more session so the SI gap also applies when S is zero.
private theorem tags_lt (hk : 1 ≤ K) (S c c' : ℕ) :
    ∃ N, ∀ V ≥ N, c * pairBits K V S + c' < Nat.clog 2 (V+1) := by
  let a := (S+1+(K*2+K)) * K * Nat.clog 2 2 + 1
  obtain ⟨N,hN⟩ := SI.Front.front_gap hk (Nat.succ_pos S) (K*2*c) (K*2*c'+a)
  refine ⟨N,fun V hv => lt_of_not_ge fun h => hN V hv ?_⟩
  have hm : pairBits K V S ≤ pairBits K V (S+1) := by
    unfold pairBits
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_succ S) _)) _) _
  have hb := h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left c hm) c')
  apply (SI.Front.usesBits_code 2 K V (S+1)).mono_bits
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left (K*2) hb) _) _) ?_
  unfold a
  exact le_of_eq (by ring)

/-- With `1 ≤ K` and any session limit, for all sufficiently large `V` the bound
`letterBits 2 K V` fails on `SI.Within 2 K V S` for the class of SER checkers
correct on `Admissible.updateStale 2`. -/
theorem not_needsBits_letters_two (hk : 1 ≤ K) (S : ℕ) :
    ∃ N, ∀ V ≥ N, ¬ NeedsBits .ser (Admissible.updateStale 2)
      (SI.Within 2 K V S) (letterBits 2 K V) := by
  obtain ⟨N,hN⟩ := tags_lt hk S 353 0
  refine ⟨N,fun V hv => Pair.not_needsBits ?_⟩
  have h := hN V hv
  have he := Nat.mul_le_mul_right (Nat.clog 2 (V+1)) (show 1 ≤ K*2 by omega)
  rw [Nat.one_mul] at he
  unfold letterBits
  omega

/-- Fix `1 ≤ K`, `1 ≤ S` and constants `c` and `c'`. For all sufficiently large `V`,
the SER window states on `SI.Within 2 K V S` have no code of
`c * pairBits K V S + c'` bits. -/
theorem front_gap (hk : 1 ≤ K) (hs : 1 ≤ S) (c c' : ℕ) :
    ∃ N, ∀ V ≥ N, ¬ (checker 2).UsesBits (SI.Within 2 K V S)
      (c * pairBits K V S + c') := by
  obtain ⟨N,hN⟩ := tags_lt hk S c (c'+1)
  refine ⟨N,fun V hV hh => ?_⟩
  have hv : V ≤ V^K := by
    rcases Nat.eq_zero_or_pos V with rfl | hp
    · exact Nat.zero_le _
    · simpa using Nat.pow_le_pow_right hp hk
  have hb := hv.trans (front_values_card (by decide : 1 ≤ 2) hs hh)
  apply (hN V hV).not_ge
  apply Nat.clog_le_of_le_pow
  rw [← Nat.add_assoc,Nat.pow_succ]
  have := Nat.two_pow_pos (c * pairBits K V S + c')
  omega

/-- Fix positive `K` and `S`. Let the value limit `V` range over all `V ≥ 2`.
At depth two, no constants `c` and `c'` give the SER window checker a tight bound
across this entire family. This holds for every lower bound on `SI.Within 2 K V S`
that applies to all SER checkers correct on `Admissible.updateStale 2`. -/
theorem not_tightBits_two (hk : 1 ≤ K) (hs : 1 ≤ S) (L : {V : ℕ // 2 ≤ V} → ℕ) (c c' : ℕ) :
    ¬ (checker 2).TightBits .ser (Admissible.updateStale 2)
      (fun v : {V : ℕ // 2 ≤ V} => SI.Within 2 K v.val S) L c c' := by
  intro h
  obtain ⟨N,hN⟩ := front_gap hk hs c c'
  exact hN (max N 2) (le_max_left _ _) (h.usesBits (n := ⟨max N 2,le_max_right _ _⟩)
    Pair.monitors (Pair.usesBits K (max N 2) S))

end IsolationMonitoring.Optimal.SER.Window
