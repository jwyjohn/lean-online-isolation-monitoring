module

public import IsolationMonitoring.Monitoring.Optimal.Bridge
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowRangeGrowth
public import IsolationMonitoring.Monitoring.Optimal.SER.WindowSize
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeAll
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeSmallCount

/-!
# SER bit bounds for all depths

`allDepthChecker` uses one state at depths zero and one. It uses bit tests at
depth two and the SER window checker at greater depths. At every depth it
monitors SER on `Admissible.updateStale d`.

Assume `1 ≤ K`, `1 ≤ S` and `2 ≤ V`. On `SI.Within d K V S`, `monitors_tightBits_all`
gives factor 2160 and additive term zero for a code of the reached states.
The lower bound applies to all SER checkers correct on the full promise.
`growth_spec_all_si_ser` gives common bit bounds for SI and SER.
Both bounds are zero at depths zero and one.

At depths zero and one, the original SER window checker and the SI front
checker reach equal numbers of states on `SI.Within d K V S`. Each reaches
one state at depth zero. At depth one each retains the latest value of each
key with a writer. Each reaches `(V+1)^K` states for positive `S` and one state
for `S = 0`. For fixed positive `K` and `S`, `not_tightBits_one` excludes a
constant factor and additive term for the SER window checker over all `V ≥ 2`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open OnlineChecker Admissible Staleness
open SI.Front (allDepthLower allDepthGrowth)

/-- Use one state at depths zero and one. Use the SER range checker at greater depths. -/
def allDepthChecker (d : ℕ) : OnlineChecker ℕ ℕ :=
  if d ≤ 1 then Staleness.unitChecker ℕ ℕ else rangeChecker d

/-- Decide equality of the states of the selected SER checker at each depth. -/
instance (d : ℕ) : DecidableEq (allDepthChecker d).State := by
  unfold allDepthChecker
  split
  · exact inferInstanceAs (DecidableEq Unit)
  · infer_instance

/-- At every depth the selected SER checker is correct on `updateStale d`.
Assume `1 ≤ S`, `1 ≤ K` and `2 ≤ V`. On `SI.Within d K V S` the reached states have
a code of at most `2160 * allDepthLower d K V S` bits. Each SER checker correct
on the full promise needs at least `allDepthLower d K V S` bits on this class. -/
theorem monitors_tightBits_all (d : ℕ) :
    (allDepthChecker d).Monitors .ser (updateStale d) ∧
      (allDepthChecker d).TightBits .ser (updateStale d)
        (fun p : SI.Within.RangeLimits => SI.Within d p.val.2.1 p.val.2.2 p.val.1)
        (fun p => allDepthLower d p.val.2.1 p.val.2.2 p.val.1) 2160 0 := by
  by_cases hd : d ≤ 1
  · simp only [allDepthChecker, allDepthLower, ite_eq_left hd]
    exact ⟨OnlineChecker.monitors_unit .ser hd, fun _ => OnlineChecker.usesBits_unit _,
      fun _ => (OnlineChecker.needsBits_small_iff .ser hd).mpr rfl⟩
  · simp only [allDepthChecker, allDepthLower, ite_eq_right hd]
    exact monitors_tightBits d (Nat.lt_of_not_ge hd)

variable {d K V S b : ℕ} {l r : List (Arrival ℕ ℕ)}

/-- Assume `1 ≤ K`, `1 ≤ S` and `2 ≤ V`. At every depth the selected checker monitors
SER on `updateStale d`. Its states on `SI.Within d K V S` have a code of at most
`2160 * allDepthGrowth d K V S` bits. Each SER checker correct on the full promise
needs at least `(allDepthGrowth d K V S + 562) / 563` bits on that class. -/
theorem growth_spec_all (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : 2 ≤ V) :
    (allDepthChecker d).Monitors .ser (updateStale d) ∧
    (allDepthChecker d).UsesBits (SI.Within d K V S) (2160 * allDepthGrowth d K V S) ∧
    NeedsBits .ser (updateStale d) (SI.Within d K V S)
      ((allDepthGrowth d K V S + 562) / 563) := by
  by_cases hd : d ≤ 1
  · simp only [allDepthChecker, allDepthGrowth, ite_eq_left hd, Nat.mul_zero]
    exact ⟨OnlineChecker.monitors_unit .ser hd, OnlineChecker.usesBits_unit _,
      (OnlineChecker.needsBits_small_iff .ser hd).mpr rfl⟩
  · simp only [allDepthChecker, allDepthGrowth, ite_eq_right hd]
    exact growth_spec (Nat.lt_of_not_ge hd) hk hs hv

/-- Assume `1 ≤ K`, `1 ≤ S` and `2 ≤ V`. For SI and SER the selected checkers are
correct on `updateStale d` at every depth. Each has a code of at most
`2160 * allDepthGrowth d K V S` bits on `SI.Within d K V S`. For each level, every
checker correct on the full promise needs at least `(allDepthGrowth d K V S + 562) / 563`
bits on that class. -/
theorem growth_spec_all_si_ser (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : 2 ≤ V) :
    ((SI.Front.allDepthChecker d).Monitors .si (updateStale d) ∧
      (SI.Front.allDepthChecker d).UsesBits (SI.Within d K V S)
        (2160 * allDepthGrowth d K V S) ∧
      NeedsBits .si (updateStale d) (SI.Within d K V S)
        ((allDepthGrowth d K V S + 562) / 563)) ∧
    ((allDepthChecker d).Monitors .ser (updateStale d) ∧
      (allDepthChecker d).UsesBits (SI.Within d K V S) (2160 * allDepthGrowth d K V S) ∧
      NeedsBits .ser (updateStale d) (SI.Within d K V S)
        ((allDepthGrowth d K V S + 562) / 563)) :=
  ⟨SI.Front.growth_spec_all hk hs hv, growth_spec_all hk hs hv⟩

/-! ### The original window checker at depths zero and one -/

private theorem small_spec (hd : d ≤ 1) (hl : updateStale d l) :
    ∃ (σ : State) (τ : SI.Front.Core ℕ ℕ),
      (checker d).run l = some σ ∧ (SI.Front.checker ℕ ℕ d).run l = some τ ∧
      σ.paths = ∅ ∧ τ.front = (fun _ _ => none) ∧
      ∀ k v i, ((k,v),i) ∈ σ.slots ↔ (τ.window k)[i]? = some v := by
  have hs : ((checker d).run l : Option State).isSome :=
    (monitors d l hl).mpr (Admissible.sat_small .ser hd hl)
  have ht : ((SI.Front.checker ℕ ℕ d).run l : Option (SI.Front.Core ℕ ℕ)).isSome :=
    (SI.Front.monitors_updateStale d l hl).mpr (Admissible.sat_small .si hd hl)
  obtain ⟨σ,hσ⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨τ,hτ⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨_,hw⟩ := inv_run hl hσ
  have hf := SI.Front.run_spec hl.1 hl.2
  rw [hτ] at hf
  change SI.Front.Inv d l τ at hf
  refine ⟨σ, τ, hσ, hτ, ?_, ?_, ?_⟩
  · apply Finset.eq_empty_of_forall_notMem
    rintro ⟨x,q⟩ hp
    obtain ⟨i,hi,_⟩ := hw.path_slot hp
    omega
  · funext q k
    apply Option.not_isSome_iff_eq_none.mp
    intro he
    obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp he
    have := (SI.Front.stored hτ hi).2.1
    omega
  · intro k v i
    rw [hw.slots, hf.window]
    exact ⟨fun ⟨hi,hv⟩ => (List.getElem?_take_of_lt hi).trans hv, get_version⟩

/-- At depths zero and one, two inputs in `updateStale d` reach equal SER window
states exactly when they reach equal SI front states. -/
theorem run_eq_iff_front_small (hd : d ≤ 1) (hl : updateStale d l) (hr : updateStale d r) :
    (checker d).run l = (checker d).run r ↔
      (SI.Front.checker ℕ ℕ d).run l = (SI.Front.checker ℕ ℕ d).run r := by
  obtain ⟨σ,τ,hσ,hτ,hp,hf,hw⟩ := small_spec hd hl
  obtain ⟨σ',τ',hσ',hτ',hp',hf',hw'⟩ := small_spec hd hr
  rw [hσ, hσ', hτ, hτ']
  change some σ = some σ' ↔ some τ = some τ'
  rw [Option.some.injEq, Option.some.injEq]
  constructor
  · rintro rfl
    refine SI.Front.Core.ext ?_ (hf.trans hf'.symm)
    exact funext fun k => List.ext_getElem? fun i => Option.ext fun v =>
      (hw k v i).symm.trans (hw' k v i)
  · rintro rfl
    refine congrArg₂ State.mk ?_ (hp.trans hp'.symm)
    exact Finset.ext fun ⟨⟨k,v⟩,i⟩ => (hw k v i).trans (hw' k v i).symm

/-- At depths zero and one, the SER window checker and the SI front checker reach
the same number of states on `SI.Within d K V S` for all name limits. -/
theorem ncard_eq_front_small (hd : d ≤ 1) (K V S : ℕ) :
    ((checker d).run '' {l | SI.Within d K V S l}).ncard =
      ((SI.Front.checker ℕ ℕ d).run '' {l | SI.Within d K V S l}).ncard := by
  obtain ⟨rep,hr⟩ := (checker d).exists_run_repr (updateStale d)
  let f := (SI.Front.checker ℕ ℕ d).run ∘ rep
  have hf (l) (hl : updateStale d l) : f ((checker d).run l) = (SI.Front.checker ℕ ℕ d).run l :=
    (run_eq_iff_front_small hd (hr l hl).1 hl).mp (hr l hl).2
  refine Set.BijOn.ncard_eq (f := f) ⟨?_, ?_, ?_⟩
  · rintro _ ⟨l,hl,rfl⟩
    exact ⟨l,hl,(hf l hl.1).symm⟩
  · rintro _ ⟨l,hl,rfl⟩ _ ⟨r,hr,rfl⟩ he
    rw [hf l hl.1, hf r hr.1] at he
    exact (run_eq_iff_front_small hd hl.1 hr.1).mpr he
  · rintro _ ⟨l,hl,rfl⟩
    exact ⟨_,⟨l,hl,rfl⟩,hf l hl.1⟩

/-- At depth zero, the SER window checker stays in its initial state on `updateStale 0`. -/
theorem run_zero (hl : updateStale 0 l) : (checker 0).run l = (checker 0).init :=
  (run_eq_iff_front_small (Nat.zero_le _) hl
    (r := []) ⟨noBlindOverwrite_nil, fresh_nil _⟩).mpr (SI.Front.run_zero hl)

/-- At depth zero, the SER window checker reaches one state on `SI.Within 0 K V S`
for all name limits. -/
theorem ncard_window_zero (K V S : ℕ) :
    ((checker 0).run '' {l | SI.Within 0 K V S l}).ncard = 1 :=
  (ncard_eq_front_small (d := 0) (Nat.zero_le _) K V S).trans (SI.Front.ncard_front_zero K V S)

/-- The SER window checker needs zero bits on all inputs of `updateStale 0`. -/
theorem usesBits_window_zero : (checker 0).UsesBits (updateStale 0) 0 :=
  ⟨fun _ => ⟨0, Nat.two_pow_pos _⟩, fun _ _ hl hr _ => (run_zero hl).trans (run_zero hr).symm⟩

/-- On `SI.Within 1 K V S` the SER window checker reaches exactly `(V+1)^K` states
for `1 ≤ S`. For `S = 0` only the empty input is possible. -/
theorem ncard_window_one (K V S : ℕ) :
    ((checker 1).run '' {l | SI.Within 1 K V S l}).ncard =
      if S = 0 then 1 else (V+1)^K :=
  (ncard_eq_front_small le_rfl K V S).trans (SI.Front.ncard_front_one K V S)

/-- For `1 ≤ S`, the SER window states on `SI.Within 1 K V S` have a code of `b` bits
exactly when `b` is at least the ceiling binary logarithm of `(V+1)^K`. -/
theorem usesBits_window_one_iff (hs : 1 ≤ S) :
    (checker 1).UsesBits (SI.Within 1 K V S) b ↔ Nat.clog 2 ((V+1)^K) ≤ b := by
  constructor
  · rintro ⟨enc,he⟩
    have hi : Set.InjOn enc ((checker 1).run '' {l | SI.Within 1 K V S l}) := by
      rintro _ ⟨l,hl,rfl⟩ _ ⟨r,hr,rfl⟩
      exact he l r hl hr
    have h := Set.ncard_le_ncard_of_injOn enc (fun _ _ => Set.mem_univ _) hi
    rw [ncard_window_one, ite_eq_right (Nat.ne_of_gt hs), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin] at h
    exact Nat.clog_le_of_le_pow h
  · exact fun h => usesBits_of_front ((SI.Front.usesBits_front_one_iff hs).mpr h)

/-- Fix positive key and session limits. Let the value limit `V` range over all `V ≥ 2`.
At depth one no constant factor and additive term give a tight bound for the SER
window checker on `SI.Within 1 K V S`. The comparison covers all SER checkers correct
on `updateStale 1`. -/
theorem not_tightBits_one (hk : 1 ≤ K) (hs : 1 ≤ S)
    (L : {V : ℕ // 2 ≤ V} → ℕ) (c c' : ℕ) :
    ¬ (checker 1).TightBits .ser (updateStale 1)
      (fun v : {V : ℕ // 2 ≤ V} => SI.Within 1 K v.val S) L c c' := by
  intro h
  apply SI.Front.not_tightBits_one hk hs L c c'
  refine ⟨fun v => (SI.Front.usesBits_front_one_iff hs).mpr
    ((usesBits_window_one_iff hs).mp (h.1 v)), fun v => ?_⟩
  exact (OnlineChecker.needsBits_small_iff .si le_rfl).mpr
    ((OnlineChecker.needsBits_small_iff .ser le_rfl).mp (h.2 v))

end IsolationMonitoring.Optimal.SER.Window
