module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontExactProbes

/-!
# Relative exactness of the SI front checker

The inputs have no blind overwrite and arrival staleness at most `d`. For fixed
`K ≥ 1` and `V ≥ d ≥ 2`, `tightBits` gives tight bounds in the session limit `S`.
The bounds count bits for an injective code of the reached states on `SI.Within d K V S`.
The results in `FrontTight` also give bounds in sessions and keys for some parameter
ranges. For example, `tightBits_keys` gives factor two for `K ≤ S` and `2 ≤ d ≤ 3`
with `d ≤ V` and an additive term for a fixed key limit.

For infinitely many values, the checker is exact on inputs with the same admissible
continuations. The admissible continuations determine the windows. The SI verdicts
of the probes determine each minimum lag. For `d ≥ 2`, no correct checker on natural
keys and values is exact on the full input class.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Admissible OnlineChecker

section

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]
  {l r : List (Arrival κ ν)} {σ τ : Core κ ν} {q : Role κ} {k : κ} {d i : ℕ}

private theorem transfer {w : List (Arrival κ ν)} {P Q : Prop}
    (hn : ¬ Distinguishable .si (updateStale d) l r)
    (hl : updateStale d (l ++ w) ∧ (ofTrace (l ++ w) ⊨ .si ↔ ¬ P))
    (hr : updateStale d (r ++ w) ∧ (ofTrace (r ++ w) ⊨ .si ↔ ¬ Q)) (hp : P) : Q :=
  by_contra fun hq => hn ⟨w, hl.1, hr.1, fun he => hl.2.mp (he.mpr (hr.2.mpr hq)) hp⟩

variable [Infinite ν]

private theorem covers_imp (hl : updateStale d l) (hr : updateStale d r)
    (hs : SameFutures (updateStale d) l r) (hn : ¬ Distinguishable .si (updateStale d) l r)
    (h : Inv d l σ) (h' : Inv d r τ) (hq : q.valid d = true)
    (hi : i + 1 < ((versions l k).take d).length) (hc : σ.covers q k i = true) :
    τ.covers q k i = true := by
  have hw := window_eq hl hr hs
  obtain ⟨v, hv⟩ : ∃ v, ((versions l k).take d)[i + 1]? = some v :=
    ⟨_, List.getElem?_eq_getElem hi⟩
  have hv' := hv
  rw [hw k] at hv'
  obtain ⟨s, hsid⟩ := exists_unused_session (l ++ r)
  have sl : ∀ c ∈ l, c.sid ≠ s := fun c h => hsid c (List.mem_append_left _ h)
  have sr : ∀ c ∈ r, c.sid ≠ s := fun c h => hsid c (List.mem_append_right _ h)
  obtain ⟨x, hx⟩ := h.member_of_covers hi hq hc
  cases q with
  | last t => exact transfer hn (h.read_parent hl hv t) (h'.read_parent hr hv' t) hc
  | version u j =>
    obtain ⟨b, hb, _⟩ := hx
    have hj : j < d := of_decide_eq_true hq
    have he : ((versions l u).take d)[j]? = some b := by rwa [List.getElem?_take_of_lt hj]
    have he' := he
    rw [hw u] at he'
    exact transfer hn (h.read_version hl sl he hv) (h'.read_version hr sr he' hv') hc
  | readers u =>
    by_cases hk : k = u
    · subst u
      exact h'.readers_self (by rw [← hw]; exact hi)
    have hj : 0 < d := by
      have := List.length_take_le d (versions l k)
      omega
    have hu : ∃ w, Writer l u 0 w := by
      rcases hx with hx | ⟨w, _, hw, _⟩
      · exact ⟨x, hx⟩
      · exact ⟨w, hw⟩
    obtain ⟨_, b, hb, _⟩ := hu
    have he : ((versions l u).take d)[0]? = some b := by rwa [List.getElem?_take_of_lt hj]
    have he' := he
    rw [hw u] at he'
    obtain ⟨z, hz, hz'⟩ := unused_value l r u
    exact transfer hn (h.read_group hl sl he hz hk hv) (h'.read_group hr sr he' hz' hk hv') hc

private theorem front_le (hl : updateStale d l) (hr : updateStale d r)
    (hs : SameFutures (updateStale d) l r) (hn : ¬ Distinguishable .si (updateStale d) l r)
    (hσ : (checker κ ν d).run l = some σ) (hτ : (checker κ ν d).run r = some τ)
    (he : σ.front q k = some i) : ∃ j, τ.front q k = some j ∧ j ≤ i := by
  have h := run_spec hl.1 hl.2
  have h' := run_spec hr.1 hr.2
  rw [hσ] at h
  rw [hτ] at h'
  change Inv d l σ at h
  obtain ⟨hq, _, hi⟩ := stored hσ he
  rw [h.window] at hi
  have ht := covers_imp hl hr hs hn h h' hq hi (by simp [Core.covers, he])
  cases e : τ.front q k with
  | none => simp [Core.covers, e] at ht
  | some j => exact ⟨j, rfl, by simpa [Core.covers, e] using ht⟩

private theorem core_eq (hl : updateStale d l) (hr : updateStale d r)
    (hs : SameFutures (updateStale d) l r) (hn : ¬ Distinguishable .si (updateStale d) l r)
    (hσ : (checker κ ν d).run l = some σ) (hτ : (checker κ ν d).run r = some τ) :
    σ = τ := by
  have h := run_spec hl.1 hl.2
  have h' := run_spec hr.1 hr.2
  rw [hσ] at h
  rw [hτ] at h'
  change Inv d l σ at h
  change Inv d r τ at h'
  refine Core.ext (funext fun k => ?_) ?_
  · rw [h.window, h'.window, window_eq hl hr hs]
  funext q k
  have hn' : ¬ Distinguishable .si (updateStale d) r l := fun hd => hn (distinguishable_symm hd)
  cases e : σ.front q k with
  | none =>
    cases e' : τ.front q k with
    | none => rfl
    | some j =>
      obtain ⟨i, hi, _⟩ := front_le hr hl hs.symm hn' hτ hσ e'
      rw [e] at hi
      contradiction
  | some i =>
    obtain ⟨j, hj, hji⟩ := front_le hl hr hs hn hσ hτ e
    obtain ⟨t, ht, htj⟩ := front_le hr hl hs.symm hn' hτ hσ hj
    rw [e] at ht
    obtain rfl := Option.some.inj ht
    rw [hj, Nat.le_antisymm htj hji]

/-- Assume infinitely many values. For two inputs of `updateStale d` with the same
admissible continuations, different states imply different SI verdicts on some such
continuation. The update probes use a value that neither input has written on the key. -/
theorem exactRel_of_infinite (d : ℕ) :
    (checker κ ν d).ExactRel .si (updateStale d) (updateStale d) := by
  intro l r hl hr hs he
  by_contra hn
  have hv : ofTrace l ⊨ .si ↔ ofTrace r ⊨ .si :=
    by_contra fun h => hn ⟨[], by simpa using hl, by simpa using hr, by simpa using h⟩
  rw [← monitors_updateStale d l hl, ← monitors_updateStale d r hr] at hv
  change ((checker κ ν d).run l : Option (Core κ ν)).isSome = true ↔
    ((checker κ ν d).run r : Option (Core κ ν)).isSome = true at hv
  apply he
  cases hσ : (checker κ ν d).run l <;> cases hτ : (checker κ ν d).run r
  · rfl
  · simp [hσ, hτ] at hv
  · simp [hσ, hτ] at hv
  exact congrArg some (core_eq hl hr hs hn hσ hτ)

end

/-- On natural keys and values, two inputs in `updateStale d` with the same admissible
continuations reach different states only if some such continuation gives different
SI verdicts. An unused value is always available for the update probe. -/
theorem exactRel (d : ℕ) :
    (checker ℕ ℕ d).ExactRel .si (updateStale d) (updateStale d) :=
  exactRel_of_infinite d

/-- For two inputs in `updateStale d` with the same admissible continuations, the states
are equal exactly when no such continuation gives different SI verdicts. -/
theorem run_eq_iff {d : ℕ} {l r : List (Arrival ℕ ℕ)}
    (hl : updateStale d l) (hr : updateStale d r)
    (hs : SameFutures (updateStale d) l r) :
    (checker ℕ ℕ d).run l = (checker ℕ ℕ d).run r ↔
      ¬ Distinguishable .si (updateStale d) l r :=
  (exactRel d).run_eq_iff (monitors_updateStale d) hl hr hs

/-- Let the inputs in `Q` belong to `updateStale d` and have the admissible continuations
of `l₀`. Let `C` monitor SI on all of `updateStale d` and reach finitely many states on `Q`.
The front checker reaches at most that many states on `Q`. -/
theorem ncard_le_sameFutures {d : ℕ} {C : OnlineChecker ℕ ℕ}
    (hm : C.Monitors .si (updateStale d)) {Q : Set (List (Arrival ℕ ℕ))}
    {l₀ : List (Arrival ℕ ℕ)}
    (hQ : ∀ l ∈ Q, updateStale d l ∧ SameFutures (updateStale d) l₀ l)
    (hfin : (C.run '' Q).Finite) :
    ((checker ℕ ℕ d).run '' Q).ncard ≤ (C.run '' Q).ncard :=
  (exactRel d).ncard_le hm hQ hfin

/-- Let the inputs in `Q` belong to `updateStale d` and have the admissible continuations
of `l₀`. Let `C` monitor SI on all of `updateStale d`. If `b` bits suffice to encode its states
on `Q`, they suffice to encode the states of the front checker on `Q`. -/
theorem usesBits_sameFutures {d : ℕ} {C : OnlineChecker ℕ ℕ}
    (hm : C.Monitors .si (updateStale d)) {Q : List (Arrival ℕ ℕ) → Prop}
    {l₀ : List (Arrival ℕ ℕ)}
    (hQ : ∀ l, Q l → updateStale d l ∧ SameFutures (updateStale d) l₀ l)
    {b : ℕ} (hb : C.UsesBits Q b) : (checker ℕ ℕ d).UsesBits Q b :=
  (exactRel d).usesBits hm hQ hb

open Optimal.LowerBound

/-- For `d ≥ 2`, no checker correct for SI on `updateStale d` is exact on the full class.
Two inputs that satisfy SI have a separating continuation. Neither input has a separating
continuation in common with the empty input. -/
theorem not_exact {d : ℕ} (hd : 2 ≤ d) {C : OnlineChecker ℕ ℕ}
    (hm : C.Monitors .si (updateStale d)) :
    ¬ C.Exact .si (updateStale d) (updateStale d) := by
  let f : Fin 1 → Fin (2 - 1) → Bool := fun _ _ => false
  let g : Fin 1 → Fin (2 - 1) → Bool := fun _ _ => true
  have hne : f ≠ g := fun h => Bool.noConfusion (congrFun (congrFun h 0) 0)
  have adm (p : Fin 1 → Fin (2 - 1) → Bool) : updateStale d (Subsets.input 2 p) :=
    (Subsets.within_input (S := 2) (V := 2) p hd (by decide) le_rfl).1
  exact not_exact_of_distinguishable (fun _ h => h.1.writerFirst) hm
    ⟨noBlindOverwrite_nil, fresh_nil d⟩ (adm f) (adm g)
    (Subsets.sat_input (S := 2) .si f) (Subsets.sat_input (S := 2) .si g)
    (Subsets.distinguishable (S := 2) (by decide) hd hne)

/-- A checker that is correct and exact for SI on all of `updateStale d` exists exactly
when `d ≤ 1`. In this case the checker with one state can accept each input. -/
theorem exists_exact_iff (d : ℕ) :
    (∃ C : OnlineChecker ℕ ℕ, C.Monitors .si (updateStale d) ∧
      C.Exact .si (updateStale d) (updateStale d)) ↔ d ≤ 1 := by
  constructor
  · rintro ⟨_, hm, he⟩
    exact Nat.le_of_not_lt fun hd => not_exact hd hm he
  · intro hd
    refine ⟨⟨Unit, (), fun _ _ => (), fun _ => true⟩, fun _ hl => ?_, ?_⟩
    · exact ⟨fun _ => sat_of_fresh_one .si hl.1.writerFirst.1 (hl.2.mono hd), fun _ => rfl⟩
    · exact fun _ _ _ _ he => absurd (Subsingleton.elim _ _) he

end IsolationMonitoring.SI.Front
