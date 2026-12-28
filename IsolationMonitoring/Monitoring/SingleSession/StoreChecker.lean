module

public import IsolationMonitoring.Monitoring.SingleSession.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card

/-!
# The store checker

The store checker is an online checker for clean inputs with one session. It runs each
transaction on a key-value store. Its state is the store and one flag. While the flag is `true`,
the store contains the last written value of each key. The flag becomes `false` at the first
transaction that the store cannot run. Then the checker replaces the store by the empty store, and
the state does not change again.

Let the input have one session and a differentiated and well-formed history. Then the checker is
correct for each level from Read Atomic to Serializability. If an external read has no writer,
the checker can be wrong: the level ignores this read, and the store cannot run it.

Let the keys be below `K` and the values be below `V`, for all inputs. Then the number of states has
a bound for all lengths of the input. If the values have no bound, the number of states has no
bound, also with one key.

## Main definitions

* `storeChecker κ ν`: the store checker.
* `stateOf`, `storeStep`: the state for the result of a serial execution, and the step of the
  checker.
* `BoundedInput K V l`: each key of the input `l` is less than `K` and each value is less than
  `V`. The length of `l` has no bound.
* `BoundedStore K V σ`: the store `σ` has values below `V`, for keys below `K` only.
* `encodeState K V`: a code for the states that the checker reaches on the inputs
  `BoundedInput K V`.

## Main statements

* `run_storeChecker`: the state after an input is the result of the serial execution.
* `verdictAfter_storeChecker`: the verdict is `true` if and only if the serial execution in arrival
  order is possible.
* `storeChecker_monitors_of_wellFormed`: the checker is correct for each level from RA to SER on
  inputs with one session and a differentiated and well-formed history. The statement holds for
  all types of keys and values.
* `storeChecker_monitors`: the same statement for clean inputs.
* `storeChecker_monitors_anyKeys`: the same statement for writer-first inputs.
* `storeChecker_reachable`: on inputs with keys below `K` and values below `V`, the checker
  reaches at most `(V + 1) ^ K + 1` states.
* `storeChecker_usesBits_of_le`, `storeChecker_usesBits`: `K * ⌈log₂ (V + 1)⌉ + 1` bits are
  sufficient for these states.
-/

@[expose] public section

namespace IsolationMonitoring.SingleSession

open History

section Checker

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {I : Level}

/--
The state of the store checker for the result of a serial execution. If the execution is not
possible, the flag is `false` and the store is empty.
-/
def stateOf : Option (Store κ ν) → Store κ ν × Bool
  | some σ => (σ, true)
  | none => (Store.empty, false)

/--
The step of the store checker. If the flag is `true`, run the transaction on the store. If the
flag is `false`, the state does not change.
-/
def storeStep (s : Store κ ν × Bool) (a : Arrival κ ν) : Store κ ν × Bool :=
  if s.2 then stateOf (a.txn.exec s.1) else s

/--
The store checker. The state is a store and a flag. For each arrival, the checker runs the
transaction on the store. If the store cannot run the transaction, the flag becomes `false` and the
checker does not keep the store. The verdict is the flag.
-/
def storeChecker (κ ν : Type) [DecidableEq κ] [DecidableEq ν] : OnlineChecker κ ν where
  State := Store κ ν × Bool
  init := (Store.empty, true)
  step := storeStep
  verdict s := s.2

/-- From a store with the flag `true`, the steps compute the serial execution. -/
theorem foldl_storeStep (σ : Store κ ν) (l : List (Arrival κ ν)) :
    l.foldl storeStep (σ, true) = stateOf (execAll σ (l.map Arrival.txn)) := by
  induction l generalizing σ with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, List.map_cons, execAll]
    change l.foldl storeStep (stateOf (a.txn.exec σ)) = _
    cases a.txn.exec σ with
    | none => exact List.foldl_fixed' (fun _ => rfl) l
    | some σ' => exact ih σ'

/-- The state after an input is the result of the serial execution in arrival order. -/
theorem run_storeChecker (l : List (Arrival κ ν)) :
    (storeChecker κ ν).run l = stateOf (execAll Store.empty (l.map Arrival.txn)) :=
  foldl_storeStep _ l

/-- The verdict is `true` if and only if the serial execution in arrival order is possible. -/
theorem verdictAfter_storeChecker (l : List (Arrival κ ν)) :
    (storeChecker κ ν).verdictAfter l = (execAll Store.empty (l.map Arrival.txn)).isSome := by
  change ((storeChecker κ ν).run l).2 = _
  rw [run_storeChecker]
  cases execAll Store.empty (l.map Arrival.txn) <;> rfl

/--
**The store checker is correct for each level from RA to SER** on inputs with one session and a
differentiated and well-formed history.
-/
theorem storeChecker_monitors_of_wellFormed (hI : .ra ≤ I) :
    (storeChecker κ ν).Monitors I fun l =>
      (ofTrace l).Differentiated ∧ (ofTrace l).WellFormed ∧ SingleSession l := by
  rintro l ⟨hd, hwf, hs⟩
  rw [verdictAfter_storeChecker, sat_iff_execAll hs hd hwf hI]

/-- The store checker is correct for each level from RA to SER on writer-first inputs with one
session. -/
theorem storeChecker_monitors_anyKeys (hI : .ra ≤ I) :
    (storeChecker κ ν).Monitors I OneSessionAnyKeys :=
  (storeChecker_monitors_of_wellFormed hI).mono fun _ h =>
    ⟨h.1.differentiated, h.1.wellFormed, h.2⟩

end Checker

/-- **The store checker is correct for each level from RA to SER** on clean inputs with one
session. -/
theorem storeChecker_monitors {I : Level} (hI : .ra ≤ I) :
    (storeChecker ℕ ℕ).Monitors I fun l => Targets.Clean l ∧ SingleSession l :=
  (storeChecker_monitors_of_wellFormed hI).mono fun _ h =>
    ⟨(Targets.clean_iff.mp h.1).1, (Targets.clean_iff.mp h.1).2, h.2⟩

/-! ### The memory of the store checker -/

variable {K V : ℕ}

/-- Each key of the input is less than `K` and each value is less than `V`. -/
def BoundedInput (K V : ℕ) (l : List (Arrival ℕ ℕ)) : Prop :=
  ∀ a ∈ l, ∀ o ∈ a.txn.ops, o.key < K ∧ o.val < V

/-- The store has values below `V` for keys below `K` only. -/
def BoundedStore (K V : ℕ) (σ : Store ℕ ℕ) : Prop := ∀ k v, σ k = some v → k < K ∧ v < V

theorem boundedStore_empty : BoundedStore K V Store.empty := fun _ _ h => by
  simp [Store.empty] at h

/-- A transaction with bounded operations keeps the bounds of the store. -/
theorem BoundedStore.apply {σ : Store ℕ ℕ} (hσ : BoundedStore K V σ) {T : Txn ℕ ℕ}
    (hT : ∀ o ∈ T.ops, o.key < K ∧ o.val < V) : BoundedStore K V (T.apply σ) := by
  intro k v hv
  unfold Txn.apply at hv
  cases he : T.lastWrite k with
  | none => exact hσ k v (by simpa [he] using hv)
  | some w =>
    obtain rfl : w = v := by simpa [he] using hv
    exact hT _ (Txn.mem_ops_of_lastWrite he)

theorem BoundedStore.execAll {σ σ' : Store ℕ ℕ} (hσ : BoundedStore K V σ)
    {l : List (Arrival ℕ ℕ)} (hl : BoundedInput K V l)
    (h : execAll σ (l.map Arrival.txn) = some σ') : BoundedStore K V σ' := by
  induction l generalizing σ with
  | nil =>
    cases h
    exact hσ
  | cons a l ih =>
    rw [List.map_cons, IsolationMonitoring.execAll, Option.bind_eq_some_iff] at h
    obtain ⟨σ₁, h₁, h₂⟩ := h
    rw [Txn.exec_eq_apply h₁] at h₂
    exact ih (hσ.apply (hl a List.mem_cons_self)) (fun b hb => hl b (List.mem_cons_of_mem _ hb)) h₂

/-- The part of a store with keys below `K` and values below `V`, as a finite function. -/
def restrictStore (K V : ℕ) (σ : Store ℕ ℕ) : Fin K → Option (Fin V) := fun k =>
  (σ k).bind fun v => if h : v < V then some ⟨v, h⟩ else none

theorem restrictStore_injOn : Set.InjOn (restrictStore K V) {σ | BoundedStore K V σ} := by
  intro σ₁ h₁ σ₂ h₂ h
  have key : ∀ {σ σ' : Store ℕ ℕ}, BoundedStore K V σ → restrictStore K V σ = restrictStore K V σ' →
      ∀ k v, σ k = some v → σ' k = some v := by
    intro σ σ' hσ he k v hv
    obtain ⟨hk, hv'⟩ := hσ k v hv
    have hk' := congrFun he ⟨k, hk⟩
    simp only [restrictStore, hv, Option.bind_some, hv', dite_true] at hk'
    obtain ⟨w, hw, hw'⟩ := Option.bind_eq_some_iff.mp hk'.symm
    split at hw'
    · cases hw'
      exact hw
    · cases hw'
  funext k
  exact Option.ext fun v => ⟨key h₁ h k v, key h₂ h.symm k v⟩

/--
A code for the states of the store checker. The code `none` is the state after a violation. The
code `some f` is the store `f` with the flag `true`.
-/
def encodeState (K V : ℕ) (s : Store ℕ ℕ × Bool) : Option (Fin K → Option (Fin V)) :=
  if s.2 then some (restrictStore K V s.1) else none

/-- The code is injective on the states that the checker reaches on bounded inputs. -/
theorem encodeState_injOn : Set.InjOn (encodeState K V)
    {s | ∃ l, BoundedInput K V l ∧ (storeChecker ℕ ℕ).run l = s} := by
  rintro _ ⟨l₁, h₁, rfl⟩ _ ⟨l₂, h₂, rfl⟩ h
  rw [run_storeChecker, run_storeChecker] at h ⊢
  cases e₁ : execAll Store.empty (l₁.map Arrival.txn) <;>
    cases e₂ : execAll Store.empty (l₂.map Arrival.txn) <;>
    simp only [e₁, e₂, stateOf, encodeState, ite_true, Bool.false_eq_true, ite_false,
      Option.some.injEq, reduceCtorEq] at h ⊢
  rw [restrictStore_injOn (boundedStore_empty.execAll h₁ e₁) (boundedStore_empty.execAll h₂ e₂) h]

theorem card_code (K V : ℕ) :
    Fintype.card (Option (Fin K → Option (Fin V))) = (V + 1) ^ K + 1 := by
  simp

/--
**The number of states has a bound for all lengths of the input.** On all inputs with keys below
`K` and values below `V`, the store checker reaches at most `(V + 1) ^ K + 1` states.
-/
theorem storeChecker_reachable (K V : ℕ) :
    {s | ∃ l, BoundedInput K V l ∧ (storeChecker ℕ ℕ).run l = s}.Finite ∧
      {s | ∃ l, BoundedInput K V l ∧ (storeChecker ℕ ℕ).run l = s}.ncard ≤ (V + 1) ^ K + 1 := by
  refine ⟨Set.Finite.of_injOn (Set.mapsTo_univ _ _) encodeState_injOn Set.finite_univ, ?_⟩
  have h := Set.ncard_le_ncard_of_injOn _ (fun s _ => Set.mem_univ (encodeState K V s))
    encodeState_injOn Set.finite_univ
  rwa [Set.ncard_univ, Nat.card_eq_fintype_card, card_code] at h

/-- `b` bits are sufficient for the store checker if `2 ^ b` is at least `(V + 1) ^ K + 1`. -/
theorem storeChecker_usesBits_of_le {b : ℕ} (hb : (V + 1) ^ K + 1 ≤ 2 ^ b) :
    (storeChecker ℕ ℕ).UsesBits (BoundedInput K V) b := by
  have hcard : Fintype.card (Option (Fin K → Option (Fin V))) ≤ Fintype.card (Fin (2 ^ b)) := by
    rwa [card_code, Fintype.card_fin]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨fun s => e (encodeState K V s), fun l₁ l₂ h₁ h₂ h =>
    encodeState_injOn ⟨l₁, h₁, rfl⟩ ⟨l₂, h₂, rfl⟩ (e.injective h)⟩

/--
**The memory of the store checker.** On all inputs with keys below `K` and values below `V`,
the store checker uses `K * ⌈log₂ (V + 1)⌉ + 1` bits. The length of the input has no effect on
this number.
-/
theorem storeChecker_usesBits (K V : ℕ) :
    (storeChecker ℕ ℕ).UsesBits (BoundedInput K V) (K * Nat.clog 2 (V + 1) + 1) := by
  refine storeChecker_usesBits_of_le ?_
  have h₁ : (V + 1) ^ K ≤ 2 ^ (K * Nat.clog 2 (V + 1)) := by
    rw [Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) K
  have h₂ : 0 < 2 ^ (K * Nat.clog 2 (V + 1)) := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]
  omega

end IsolationMonitoring.SingleSession
