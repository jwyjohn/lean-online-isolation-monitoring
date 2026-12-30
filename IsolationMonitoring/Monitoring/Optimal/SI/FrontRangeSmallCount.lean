module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCode
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeSmall
public import Mathlib.Data.Fintype.Option

/-!
# The number of SI front states at depths zero and one

At depth zero all windows are empty. At depth one a window is empty or contains
the latest value. At both depths there is no lag with a parent in the window.

On `SI.Within 1 K V S` with `S ≥ 1`, the SI front checker reaches exactly
`(V+1)^K` states. Write each selected key once in session 0 to realize any
assignment of the windows. The theorem `usesBits_front_one_iff` gives the exact
size limit for an injective code of these states.

One state suffices for SI on all of `Admissible.updateStale 1`. Thus the front
checker has no constant factor comparison with a fixed additive term when
`K` and `S` are positive and the value limit can grow.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open Staleness Optimal Admissible OnlineChecker

variable {d K V S b : ℕ} {l : List (Arrival ℕ ℕ)}

private theorem successful (hd : d ≤ 1) (hl : updateStale d l) :
    ∃ σ, (checker ℕ ℕ d).run l = some σ ∧ Inv d l σ := by
  have h := run_spec hl.1 hl.2
  cases he : (checker ℕ ℕ d).run l with
  | none =>
    rw [he] at h
    exact (h (sat_small .si hd hl)).elim
  | some σ =>
    rw [he] at h
    exact ⟨σ, rfl, h⟩

/-- On every admissible input at depth zero the SI front state stays empty. -/
theorem run_zero (hl : updateStale 0 l) : (checker ℕ ℕ 0).run l = some Core.empty := by
  obtain ⟨σ, he, h⟩ := successful (Nat.zero_le _) hl
  rw [he]
  apply congrArg some
  apply Core.ext
  · funext k
    rw [h.window, List.take_zero]
    rfl
  · funext q k
    cases hf : σ.front q k with
    | none => rfl
    | some i => exact (Nat.not_lt_zero i (stored he hf).2.1).elim

private theorem within_nil (d K V S : ℕ) : SI.Within d K V S [] :=
  ⟨⟨noBlindOverwrite_nil, fresh_nil _⟩, namesBelow_nil⟩

/-- At depth zero the SI front checker reaches one state for all name limits. -/
theorem ncard_front_zero (K V S : ℕ) :
    ((checker ℕ ℕ 0).run '' {l | SI.Within 0 K V S l}).ncard = 1 := by
  apply Set.ncard_eq_one.mpr
  refine ⟨some Core.empty, Set.ext fun σ => ⟨?_, ?_⟩⟩
  · rintro ⟨l, hl, rfl⟩
    exact run_zero hl.1
  · rintro (rfl : σ = some Core.empty)
    exact ⟨[], within_nil _ _ _ _, rfl⟩

/-- At depth zero the SI front checker needs zero bits on all admissible inputs. -/
theorem usesBits_front_zero :
    (checker ℕ ℕ 0).UsesBits (updateStale 0) 0 :=
  ⟨fun _ => ⟨0, Nat.two_pow_pos _⟩, fun _ _ hl hr _ => (run_zero hl).trans (run_zero hr).symm⟩

/-- Record the latest value below `V` on each key below `K`. Use `none` for
a missing value, a value outside the limit or a violation. -/
def latestCode (K V : ℕ) (o : Option (Core ℕ ℕ)) (k : Fin K) : Option (Fin V) :=
  entry V (o.bind fun σ => (σ.window k.val)[0]?)

private theorem latest_inj (K V S : ℕ) :
    Set.InjOn (latestCode K V) ((checker ℕ ℕ 1).run '' {l | SI.Within 1 K V S l}) := by
  rintro _ ⟨l, hl, rfl⟩ _ ⟨r, hr, rfl⟩ he
  obtain ⟨σ, hσ, _⟩ := successful le_rfl hl.1
  obtain ⟨τ, hτ, _⟩ := successful le_rfl hr.1
  rw [hσ, hτ] at he ⊢
  apply congrArg some
  apply encode_inj (fits_run hl.1.1 hl.1.2 hl.2 hσ) (fits_run hr.1.1 hr.1.2 hr.2 hτ)
  simp only [encode, Option.map_some, Option.some.injEq, Prod.mk.injEq]
  refine ⟨?_, funext fun _ => Subsingleton.elim (α := Option (Fin 0)) _ _⟩
  funext ⟨k, i⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact congrFun he k

private theorem realize (hs : 1 ≤ S) (x : Fin K → Option (Fin V)) (t : Finset (Fin K)) :
    ∃ l, SI.Within 1 K V S l ∧ ∀ k : Fin K,
      (versions l k.val).head? = if k ∈ t then (x k).map Fin.val else none := by
  induction t using Finset.induction_on with
  | empty => exact ⟨[], within_nil _ _ _ _, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨l, hl, he⟩ := ih
    cases hv : x i with
    | none =>
      refine ⟨l, hl, fun k => ?_⟩
      by_cases hk : k = i
      · simp [hk, he, hi, hv]
      · simp [hk, he]
    | some v =>
      let a : Arrival ℕ ℕ := ⟨0, ⟨[.write i.val v.val]⟩⟩
      have hn : ∀ c ∈ l, ¬ c.txn.Writes i.val := by
        intro c hc hw
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hw)
        have hm := mem_versions.mpr ⟨c, hc, hz⟩
        have hnil : versions l i.val = [] := List.head?_eq_none_iff.mp (by simp [he, hi])
        exact List.not_mem_nil (hnil ▸ hm)
      refine ⟨l ++ [a], ⟨⟨LowerBound.append_first hl.1.1 hn,
        fresh_concat.mpr ⟨hl.1.2, fun _ h => nomatch h⟩⟩,
        namesBelow_concat.mpr ⟨hl.2, hs, by simp [a, Op.key, Op.val]⟩⟩, fun k => ?_⟩
      by_cases hk : k = i
      · simp [hk, a, versions_concat, Txn.lastWrite, Txn.bufAux, hv]
      · have hne : k.val ≠ i.val := fun h => hk (Fin.ext h)
        simp [hk, a, versions_concat, Txn.lastWrite, Txn.bufAux, hne, he]

/-- For `S ≥ 1`, the latest values give a bijection from the states reached
on `SI.Within 1 K V S` to all assignments of an optional value to each key. -/
theorem latestCode_bijOn (K V : ℕ) (hs : 1 ≤ S) :
    Set.BijOn (latestCode K V) ((checker ℕ ℕ 1).run '' {l | SI.Within 1 K V S l})
      Set.univ := by
  refine ⟨fun _ _ => Set.mem_univ _, latest_inj K V S, ?_⟩
  intro x _
  obtain ⟨l, hl, he⟩ := realize hs x Finset.univ
  obtain ⟨σ, hσ, h⟩ := successful le_rfl hl.1
  refine ⟨some σ, ⟨l, hl, hσ⟩, ?_⟩
  funext k
  rw [latestCode, Option.bind_some, h.window, List.getElem?_take_of_lt Nat.zero_lt_one,
    ← List.head?_eq_getElem?, he, ite_eq_left (Finset.mem_univ _)]
  cases x k <;> simp [entry]

/-- At depth one, `S ≥ 1` gives exactly `(V+1)^K` states on `SI.Within 1 K V S`.
When `S = 0`, only the empty input is possible. -/
theorem ncard_front_one (K V S : ℕ) :
    ((checker ℕ ℕ 1).run '' {l | SI.Within 1 K V S l}).ncard =
      if S = 0 then 1 else (V+1)^K := by
  split
  · subst S
    have h : {l | SI.Within 1 K V 0 l} = {[]} := by
      ext l
      refine ⟨fun hl => List.eq_nil_iff_forall_not_mem.mpr fun a ha =>
        Nat.not_lt_zero _ (hl.2 a ha).1, ?_⟩
      rintro (rfl : l = [])
      exact within_nil _ _ _ _
    rw [h, Set.image_singleton, Set.ncard_singleton]
  · rename_i hs
    refine (latestCode_bijOn K V (Nat.pos_of_ne_zero hs)).ncard_eq.trans ?_
    simp [Nat.card_eq_fintype_card]

/-- For `S ≥ 1`, a code of `b` bits suffices for the SI front states on
`SI.Within 1 K V S` exactly when `b` is at least the ceiling binary logarithm
of `(V+1)^K`. -/
theorem usesBits_front_one_iff (hs : 1 ≤ S) :
    (checker ℕ ℕ 1).UsesBits (SI.Within 1 K V S) b ↔ Nat.clog 2 ((V+1)^K) ≤ b := by
  rw [Nat.clog_le_iff_le_pow Nat.one_lt_two]
  constructor
  · rintro ⟨enc, he⟩
    have hinj : Set.InjOn enc ((checker ℕ ℕ 1).run '' {l | SI.Within 1 K V S l}) := by
      rintro _ ⟨l, hl, rfl⟩ _ ⟨r, hr, rfl⟩
      exact he l r hl hr
    have h := Set.ncard_le_ncard_of_injOn enc (fun _ _ => Set.mem_univ _) hinj
    rwa [ncard_front_one, ite_eq_right (Nat.ne_of_gt hs), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin] at h
  · intro h
    obtain ⟨e⟩ : Nonempty ((Fin K → Option (Fin V)) ↪ Fin (2^b)) :=
      Function.Embedding.nonempty_of_card_le (by simpa using h)
    exact ⟨fun o => e (latestCode K V o), fun l r hl hr he =>
      latest_inj K V S ⟨l, hl, rfl⟩ ⟨r, hr, rfl⟩ (e.injective he)⟩

/-- Fix positive key and session limits. As `V` ranges over all values at least
two, the SI front checker at depth one does not satisfy `TightBits` for any
lower bound for SI checkers correct on all of `updateStale 1`. -/
theorem not_tightBits_one (hk : 1 ≤ K) (hs : 1 ≤ S)
    (L : {V : ℕ // 2 ≤ V} → ℕ) (c c' : ℕ) :
    ¬ (checker ℕ ℕ 1).TightBits .si (updateStale 1)
      (fun v : {V : ℕ // 2 ≤ V} => SI.Within 1 K v.val S) L c c' := by
  intro h
  let V := 2^c' + 2
  have hu := h.usesBits (n := ⟨V, Nat.le_add_left _ _⟩) (monitors_unit .si le_rfl)
    (usesBits_unit _)
  rw [Nat.mul_zero, Nat.zero_add, usesBits_front_one_iff hs,
    Nat.clog_le_iff_le_pow Nat.one_lt_two] at hu
  have he : V+1 ≤ (V+1)^K := by simpa using Nat.pow_le_pow_right (Nat.succ_pos V) hk
  exact (show 2^c' < V+1 by unfold V; omega).not_ge (he.trans hu)

end IsolationMonitoring.SI.Front
