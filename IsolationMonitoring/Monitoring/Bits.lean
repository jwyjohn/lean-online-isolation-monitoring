module

public import IsolationMonitoring.Machine.Space
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Finite.List

/-!
# Tools for bit bounds

The statement `C.UsesBits P b` says that the checker `C` keeps the states that it reaches on the
inputs in `P` in `b` bits. This file contains general lemmas about this statement.

A lower bound for `b` has a meaning only if `C.UsesBits P b` holds for some `b`. This is true for
each finite set of inputs `P`. It can be false for an infinite set `P`.

## Main statements

Bit bounds that hold:

* `OnlineChecker.UsesBits.mono`: a bit bound holds for each smaller set of inputs.
* `OnlineChecker.UsesBits.mono_bits`: a bit bound holds for each larger number of bits.
* `OnlineChecker.usesBits_of_card_le`: each checker needs at most `b` bits for a family of at most
  `2 ^ b` inputs.
* `OnlineChecker.exists_usesBits_of_finite`: each checker has a bit bound for each finite set of
  inputs.

Lower bounds:

* `OnlineChecker.Monitors.card_le_two_pow_of_distinguishable`: let a checker be correct on the set
  `A`, and let it keep its states on the set `P` in `b` bits. A finite family in `P` has at most
  `2 ^ b` members if its members are distinguishable in pairs for `A`.

Finite sets of inputs:

* `finite_setOf_list_of_forall_mem`: the lists with a bounded length and with elements from a
  finite set are a finite set.
* `finite_setOf_trace`: the traces with a bound on the size are a finite set. The bound limits the
  arrivals, the session indices, the transaction sizes, the keys, and the values.
* `OnlineChecker.exists_finite_monitors`: let a finite set of inputs contain each prefix of its
  members. Then a checker with a finite number of states is correct on this set.

Bits of natural numbers:

* `exists_first_testBit_ne`: two different numbers less than `2 ^ N` have a first different bit.
-/

@[expose] public section

namespace IsolationMonitoring

open History

/-- Two different numbers less than `2 ^ N` have a first different bit. Its index is less than
`N`. -/
theorem exists_first_testBit_ne {N m m' : ℕ} (hm : m < 2 ^ N) (hm' : m' < 2 ^ N) (hne : m ≠ m') :
    ∃ p < N, m.testBit p ≠ m'.testBit p ∧ ∀ k < p, m.testBit k = m'.testBit k := by
  have hex : ∃ p, m.testBit p ≠ m'.testBit p :=
    Classical.not_forall.mp (mt Nat.eq_of_testBit_eq hne)
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun k hk => not_not.mp (Nat.find_min hex hk)⟩
  by_contra hN
  have hpow := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.not_lt.mp hN)
  exact Nat.find_spec hex ((Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm hpow)).trans
    (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm' hpow)).symm)

/-- The lists with at most `n` elements from a finite set are a finite set. -/
theorem finite_setOf_list_of_forall_mem {α : Type*} {s : Set α} (hs : s.Finite) (n : ℕ) :
    {l : List α | l.length ≤ n ∧ ∀ a ∈ l, a ∈ s}.Finite := by
  have := hs.to_subtype
  refine ((List.finite_length_le s n).image (List.map Subtype.val)).subset ?_
  rintro l ⟨hlen, hmem⟩
  lift l to List s using hmem
  exact ⟨l, by simpa using hlen, rfl⟩

/--
Let `K` be a finite set of keys and `V` a finite set of values. Consider the traces with at most
`n` arrivals, session indices less than `k`, and at most `m` operations in each transaction. If
the operations use only `K` and `V`, then these traces are a finite set.
-/
theorem finite_setOf_trace {κ ν : Type} {K : Set κ} {V : Set ν} (hK : K.Finite) (hV : V.Finite)
    (n k m : ℕ) :
    {l : List (Arrival κ ν) | l.length ≤ n ∧ ∀ a ∈ l, a.sid < k ∧ a.txn.ops.length ≤ m ∧
      ∀ o ∈ a.txn.ops, o.key ∈ K ∧ o.val ∈ V}.Finite := by
  refine finite_setOf_list_of_forall_mem (s := {a : Arrival κ ν | a.sid < k ∧
    a.txn.ops.length ≤ m ∧ ∀ o ∈ a.txn.ops, o.key ∈ K ∧ o.val ∈ V}) ?_ n
  have hop : {o : Op κ ν | o.key ∈ K ∧ o.val ∈ V}.Finite := by
    refine (((hK.prod hV).image fun x => Op.read x.1 x.2).union
      ((hK.prod hV).image fun x => Op.write x.1 x.2)).subset ?_
    rintro (⟨x, v⟩ | ⟨x, v⟩) ⟨hx, hv⟩
    · exact Or.inl ⟨(x, v), ⟨hx, hv⟩, rfl⟩
    · exact Or.inr ⟨(x, v), ⟨hx, hv⟩, rfl⟩
  refine (((Set.finite_lt_nat k).prod (finite_setOf_list_of_forall_mem hop m)).image
    fun x => (⟨x.1, ⟨x.2⟩⟩ : Arrival κ ν)).subset ?_
  rintro ⟨s, ⟨ops⟩⟩ ⟨hs, hlen, hops⟩
  exact ⟨(s, ops), ⟨hs, hlen, hops⟩, rfl⟩

namespace OnlineChecker

variable {κ ν : Type} {C : OnlineChecker κ ν} {P Q : List (Arrival κ ν) → Prop} {b b' : ℕ}

/-- A bit bound for a set of inputs is a bit bound for each smaller set of inputs. -/
theorem UsesBits.mono (h : C.UsesBits Q b) (hPQ : ∀ l, P l → Q l) : C.UsesBits P b := by
  obtain ⟨enc, henc⟩ := h
  exact ⟨enc, fun l₁ l₂ h₁ h₂ => henc l₁ l₂ (hPQ l₁ h₁) (hPQ l₂ h₂)⟩

/-- A bit bound holds for each larger number of bits. -/
theorem UsesBits.mono_bits (h : C.UsesBits P b) (hb : b ≤ b') : C.UsesBits P b' := by
  obtain ⟨enc, henc⟩ := h
  have hpow : 2 ^ b ≤ 2 ^ b' := Nat.pow_le_pow_right Nat.zero_lt_two hb
  exact ⟨fun s => Fin.castLE hpow (enc s),
    fun l₁ l₂ h₁ h₂ e => henc l₁ l₂ h₁ h₂ (Fin.castLE_injective hpow e)⟩

/-- Each checker keeps its states on a family of at most `2 ^ b` inputs in `b` bits. -/
theorem usesBits_of_card_le {ι : Type*} [Fintype ι] (C : OnlineChecker κ ν)
    (u : ι → List (Arrival κ ν)) (hb : Fintype.card ι ≤ 2 ^ b) :
    C.UsesBits (fun l => ∃ i, l = u i) b := by
  classical
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin (2 ^ b)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hb)
  let enc : C.State → Fin (2 ^ b) := fun s =>
    if h : ∃ i, C.run (u i) = s then e h.choose else ⟨0, Nat.two_pow_pos b⟩
  refine ⟨enc, ?_⟩
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ heq
  have hi : ∃ i', C.run (u i') = C.run (u i) := ⟨i, rfl⟩
  have hj : ∃ j', C.run (u j') = C.run (u j) := ⟨j, rfl⟩
  simp only [enc, dite_eq_left hi, dite_eq_left hj] at heq
  rw [← hi.choose_spec, ← hj.choose_spec, e.injective heq]

/-- Each checker has a bit bound for each finite set of inputs. -/
theorem exists_usesBits_of_finite (C : OnlineChecker κ ν) (hP : {l | P l}.Finite) :
    ∃ b, C.UsesBits P b := by
  have := hP.fintype
  refine ⟨Fintype.card {l | P l}, ?_⟩
  exact (C.usesBits_of_card_le (fun l : {l | P l} => l.val) Nat.lt_two_pow_self.le).mono
    fun l hl => ⟨⟨l, hl⟩, rfl⟩

variable [DecidableEq κ] [DecidableEq ν] {I : Level} {A : List (Arrival κ ν) → Prop}

/--
Let a checker be correct for the level `I` on the set `A`. Let the members of a finite family of
inputs be in the set `P`. Let them be distinguishable in pairs for `I` and `A`. If the checker
keeps its states on `P` in `b` bits, then the family has at most `2 ^ b` members.
-/
theorem Monitors.card_le_two_pow_of_distinguishable {ι : Type*} [Fintype ι] (h : C.Monitors I A)
    (u : ι → List (Arrival κ ν)) (hP : ∀ i, P (u i))
    (hu : ∀ i j, i ≠ j → Distinguishable I A (u i) (u j)) (hb : C.UsesBits P b) :
    Fintype.card ι ≤ 2 ^ b := by
  obtain ⟨enc, henc⟩ := hb
  have hinj : Function.Injective fun i => enc (C.run (u i)) := by
    intro i j hij
    by_contra hne
    exact h.run_ne_of_distinguishable (hu i j hne) (henc _ _ (hP i) (hP j) hij)
  simpa using Fintype.card_le_of_injective _ hinj

/--
Let the set of inputs `P` be finite, and let `P` contain each prefix of its members. Then, for each
level, a checker with a finite number of states is correct on `P`. The checker keeps the input
while the input is in `P`.
-/
theorem exists_finite_monitors (I : Level) (hpre : ∀ l₁ l₂, l₁ <+: l₂ → P l₂ → P l₁)
    (hP : {l | P l}.Finite) : ∃ C : OnlineChecker κ ν, Finite C.State ∧ C.Monitors I P := by
  classical
  let next : List (Arrival κ ν) → Option {l | P l} := fun l =>
    if h : P l then some ⟨l, h⟩ else none
  let C : OnlineChecker κ ν :=
    { State := Option {l | P l}
      init := next []
      step := fun s a => s.bind fun l => next (l.val ++ [a])
      verdict := fun s => s.elim true fun l => decide (ofTrace l.val ⊨ I) }
  have hrun : ∀ l, P l → C.run l = next l := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact fun _ => rfl
    | append_singleton l a ih =>
      intro hl
      have hl' : P l := hpre _ _ (List.prefix_append _ _) hl
      rw [run_concat, ih hl']
      simp [C, next, hl']
  have := hP.to_subtype
  refine ⟨C, inferInstanceAs (Finite (Option {l | P l})), fun l hl => ?_⟩
  rw [verdictAfter, hrun l hl]
  simp [C, next, hl]

end OnlineChecker

end IsolationMonitoring
