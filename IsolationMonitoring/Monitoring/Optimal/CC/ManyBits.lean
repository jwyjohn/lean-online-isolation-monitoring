module

public import IsolationMonitoring.Foundations.FinsetSort
public import IsolationMonitoring.Monitoring.Optimal.Basic
public import IsolationMonitoring.Monitoring.Optimal.CC.ManyCorrect
public import IsolationMonitoring.Monitoring.Optimal.LowerBound
public import IsolationMonitoring.Monitoring.Optimal.Size
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Tight quadratic bit bounds for CC

`Small n` limits the names and the number of versions. For positive `n`, it permits any
number of arrivals. Only the empty input belongs to `Small 0` (`small_zero_iff`).

`encode` uses four Boolean matrices. The first matrix identifies versions by key and value.
The order and version frontiers use version indices in lexicographic order.
The session matrix uses session numbers for rows and version indices for columns.
`usesBits_quadratic` gives a code of `4 * n ^ 2 + 1` bits for states on `Small n`.
`usesBits` gives the bound `32 * (n / 2) ^ 2 + 5`. The theorem `tightBits` uses the lower
bound for each checker correct for CC on all of `Admissible.noLateWriter`. The separate
theorem `monitors` proves correctness on that domain.

These codes bound the number of reached states. They give no bound on the memory or time
of the executable checker. Each step updates finite tables. Lookups use only these tables.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.ManyKeys

open History

/-- All inputs without a late writer with names below `n` and at most `n` versions. -/
def Small (n : ℕ) (l : List (Arrival ℕ ℕ)) : Prop :=
  Admissible.noLateWriter l ∧ Bounded n l

/-- Test both admissibility and the size limit. -/
instance (n : ℕ) (l : List (Arrival ℕ ℕ)) : Decidable (Small n l) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable {n : ℕ} {l l₁ l₂ : List (Arrival ℕ ℕ)} {g g₁ g₂ : Graph} {x y : Version} {s : ℕ}

/-- Only the empty input meets the zero limit on session numbers. -/
theorem small_zero_iff : Small 0 l ↔ l = [] := by
  constructor
  · intro h
    cases l with
    | nil => rfl
    | cons a l => exact absurd (h.2.1 a List.mem_cons_self).1 (Nat.not_lt_zero _)
  · rintro rfl
    exact ⟨Admissible.noLateWriter_nil, bounded_nil⟩

/-- The input class for the bound is closed under prefixes. -/
theorem Small.of_prefix (h : Small n l₂) (hp : l₁ <+: l₂) : Small n l₁ :=
  ⟨h.1.of_prefix hp, h.2.of_prefix hp⟩

theorem card_vers (he : checker.run l = some g) : g.vers.card ≤ numVersions l := by
  induction l using List.reverseRecOn generalizing g with
  | nil =>
    obtain rfl : Graph.empty = g := Option.some.inj he
    simp [Graph.empty]
  | append_singleton l a ih =>
    cases h : checker.run l with
    | none => rw [run_concat_of_none h] at he; cases he
    | some g =>
      rw [run_concat_of_some h] at he
      rw [vers_step he, numVersions_concat]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add (ih h) ?_)
      exact (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

/-- The version at index `i` in lexicographic order. Unused indices have the pair `(0, 0)`. -/
def slot (V : Finset Version) (i : ℕ) : Version :=
  ofLex ((sortFinset (· ≤ ·) (V.map toLex.toEmbedding))[i]?.getD (toLex (0, 0)))

theorem exists_slot {V : Finset Version} (h : V.card ≤ n) (hx : x ∈ V) :
    ∃ i : Fin n, slot V i = x := by
  have hm : toLex x ∈ (V.map toLex.toEmbedding).sort (· ≤ ·) :=
    (Finset.mem_sort _).mpr (Finset.mem_map_of_mem toLex.toEmbedding hx)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  have hi' := (List.getElem?_eq_some_iff.mp hi).1
  rw [Finset.length_sort, Finset.card_map] at hi'
  exact ⟨⟨i, hi'.trans_le h⟩, by simp [slot, sortFinset_eq, hi]⟩

/-- A Boolean matrix with `n` rows and `n` columns. -/
abbrev Bits (n : ℕ) := Fin n × Fin n → Bool

/-- Four matrices for the versions, the writer order and the two types of frontiers. -/
abbrev Code (n : ℕ) := Bits n × Bits n × Bits n × Bits n

/-- Encode versions by key and value. Use session numbers for the rows of the session matrix.
Use version indices in lexicographic order for its columns and for both axes of the other
two matrices. -/
def encode (n : ℕ) (g : Graph) : Code n :=
  let v := slot g.vers
  ⟨fun p => decide ((p.1.val, p.2.val) ∈ g.vers),
    fun p => g.le (v p.1) (v p.2),
    fun p => decide (v p.2 ∈ g.sess p.1),
    fun p => decide (v p.2 ∈ g.past (v p.1))⟩

theorem slot_run (hl : Small n l) (he : checker.run l = some g) (hx : x ∈ g.vers) :
    ∃ i : Fin n, slot g.vers i = x :=
  exists_slot ((card_vers he).trans hl.2.2) hx

theorem vers_subset (hl : Small n l) (he : checker.run l = some g₁)
    (hc : encode n g₁ = encode n g₂) : g₁.vers ⊆ g₂.vers := by
  intro x hx
  obtain ⟨a, ha, hw⟩ := (vers_run he x).mp hx
  obtain ⟨hk, hv⟩ := hl.2.1.of_lastWrite ha hw
  have e := congrFun (congrArg Prod.fst hc) (⟨x.1, hk⟩, ⟨x.2, hv⟩)
  simpa [encode, hx] using e

theorem le_of_encode (hl : Small n l) (he : checker.run l = some g₁)
    (hc : encode n g₁ = encode n g₂) (hv : g₁.vers = g₂.vers)
    (h : g₁.le x y = true) : g₂.le x y = true := by
  obtain ⟨hx, hy⟩ := (inv_run hl.1 he).le_mem h
  obtain ⟨i, hi⟩ := slot_run hl he hx
  obtain ⟨j, hj⟩ := slot_run hl he hy
  have e := congrFun (congrArg (fun c => c.2.1) hc) (i, j)
  simpa [encode, ← hv, hi, hj, h] using e.symm

theorem sess_of_encode (hl : Small n l) (he : checker.run l = some g₁)
    (hc : encode n g₁ = encode n g₂) (hv : g₁.vers = g₂.vers)
    (h : y ∈ g₁.sess s) : y ∈ g₂.sess s := by
  have hi := inv_run hl.1 he
  obtain ⟨a, ha, rfl⟩ := hi.sess_used h
  obtain ⟨j, hj⟩ := slot_run hl he (hi.sess_mem h)
  have e := congrFun (congrArg (fun c => c.2.2.1) hc) (⟨a.sid, (hl.2.1 a ha).1⟩, j)
  simpa [encode, ← hv, hj, h] using e

theorem past_of_encode (hl : Small n l) (he : checker.run l = some g₁)
    (hc : encode n g₁ = encode n g₂) (hv : g₁.vers = g₂.vers)
    (h : y ∈ g₁.past x) : y ∈ g₂.past x := by
  obtain ⟨hx, hy⟩ := (inv_run hl.1 he).past_mem h
  obtain ⟨i, hi⟩ := slot_run hl he hx
  obtain ⟨j, hj⟩ := slot_run hl he hy
  have e := congrFun (congrArg (fun c => c.2.2.2) hc) (i, j)
  simpa [encode, ← hv, hi, hj, h] using e

/-- The four matrices determine each graph that the checker reaches on `Small n`. -/
theorem encode_inj (h₁ : Small n l₁) (h₂ : Small n l₂)
    (he₁ : checker.run l₁ = some g₁) (he₂ : checker.run l₂ = some g₂)
    (hc : encode n g₁ = encode n g₂) : g₁ = g₂ := by
  have hv := Finset.Subset.antisymm (vers_subset h₁ he₁ hc) (vers_subset h₂ he₂ hc.symm)
  refine Graph.ext hv ?_ ?_ ?_
  · apply Order.ext
    intro x y
    exact Bool.eq_iff_iff.mpr ⟨le_of_encode h₁ he₁ hc hv, le_of_encode h₂ he₂ hc.symm hv.symm⟩
  · funext s
    exact Finset.ext fun _ => ⟨sess_of_encode h₁ he₁ hc hv,
      sess_of_encode h₂ he₂ hc.symm hv.symm⟩
  · funext x
    exact Finset.ext fun _ => ⟨past_of_encode h₁ he₁ hc hv,
      past_of_encode h₂ he₂ hc.symm hv.symm⟩

theorem card_code (n : ℕ) : Fintype.card (Code n) = 2 ^ (4 * n ^ 2) := by
  simp only [Code, Bits, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, ← Nat.pow_add, Nat.pow_two]
  congr 1
  omega

/-- Four square matrices and one bit suffice for the states on `Small n`. -/
theorem usesBits_quadratic (n : ℕ) : checker.UsesBits (Small n) (4 * n ^ 2 + 1) := by
  have hc : Fintype.card (Option (Code n)) ≤ Fintype.card (Fin (2 ^ (4 * n ^ 2 + 1))) := by
    rw [Fintype.card_option, card_code, Fintype.card_fin, Nat.pow_succ 2 (4 * n ^ 2)]
    have := Nat.two_pow_pos (4 * n ^ 2)
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun o => e (Option.map (encode n) o), fun l₁ l₂ h₁ h₂ he => ?_⟩
  have eq := e.injective he
  cases he₁ : checker.run l₁ <;> cases he₂ : checker.run l₂ <;>
    simp only [he₁, he₂, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at eq ⊢
  · rfl
  · exact congrArg some (encode_inj h₁ h₂ he₁ he₂ eq)

/-- The bit bound in terms of the square of half the limit. -/
theorem usesBits (n : ℕ) : checker.UsesBits (Small n) (32 * (n / 2) ^ 2 + 5) := by
  apply (usesBits_quadratic n).mono_bits
  have h : n ≤ 2 * (n / 2) + 1 := by omega
  have h₂ := Nat.mul_le_mul h h
  have h₃ := Nat.le_mul_self (n / 2)
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc,
    Nat.mul_left_comm (n / 2) 2] at h₂
  rw [Nat.pow_two, Nat.pow_two]
  omega

/-- Each checker correct for CC on all of `Admissible.noLateWriter` needs at least
`(n / 2) ^ 2` bits to encode the states that it reaches on `Small n`. -/
theorem needsBits (n : ℕ) :
    OnlineChecker.NeedsBits .cc Admissible.noLateWriter (Small n) ((n / 2) ^ 2) :=
  LowerBound.needsBits_noLateWriter le_rfl n

/-- On each `Small n`, the states of this checker have a code of `32 * (n / 2) ^ 2 + 5` bits.
Every checker correct for CC on all of `Admissible.noLateWriter` needs at least `(n / 2) ^ 2`
bits there. The theorem `monitors` supplies correctness separately. -/
theorem tightBits :
    checker.TightBits .cc Admissible.noLateWriter Small (fun n => (n / 2) ^ 2) 32 5 :=
  ⟨usesBits, needsBits⟩

end IsolationMonitoring.Optimal.CC.ManyKeys
