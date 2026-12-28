module

public import IsolationMonitoring.Foundations.Counting
public import IsolationMonitoring.Monitoring.Bits
public import IsolationMonitoring.Monitoring.OneKey.Family
public import IsolationMonitoring.Checker.Reference
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.FinRange
public import Mathlib.Order.Preorder.Finite

/-!
# One key forces `N !` states or more

Session 0 writes `N` different values to key 0. The order of the writes is a permutation. The
`N !` orders are distinguishable in pairs for each of the six levels. Thus a correct online
checker is in a different state after each of the orders. The inputs use key 0 only.

## Main definitions

* `OneKey.order π`: the values `0, …, N - 1` in the order of the permutation `π`.
* `OneKey.u π`: session 0 writes the values of `order π` to key 0. The input has `N` arrivals
  and `N` operations.
* `OneKey.writerPrefixes N` contains the inputs `u π` for all permutations of `Fin N`.
* `OneKey.Small N l`: the input `l` has at most `N + 2` arrivals, at most `N + 3` operations, and
  no value larger than `N`.

## Main statements

* `OneKey.finite_writerPrefixes` gives a finite family for each `N`.
* `OneKey.mem_take_reverse_order_iff` tests if a value is among the last `d` writes.

Distinguishable inputs:

* `OneKey.distinguishable_of_ne`: two different permutations give distinguishable inputs, for
  each level and for the admissible inputs `OneKey`.
* `OneKey.rc_distinguishable_of_ne`: for RC, session 0 is sufficient.
* `OneKey.distinguishable_small`, `OneKey.rc_distinguishable_small`: the same statements for
  admissible inputs with a bound on the size.
* `OneKey.distinguishable_of_imp`: the same statement for each larger set of admissible inputs.
  Special cases are `OneKey.distinguishable_writerFirst`, `OneKey.distinguishable_prefixResolved`,
  and `OneKey.distinguishable_clean`.

The number of states:

* `OneKey.factorial_le_card_small`: a checker that is correct on the small inputs of `OneKey` has
  `N !` states or more. `OneKey.rc_factorial_le_card_small` is the statement for RC and session 0.
* `OneKey.finite_oneKey_small`: the small inputs of `OneKey` are a finite set.
* `OneKey.exists_finite_monitors_small`: such a checker with a finite number of states exists.
  `OneKey.rc_exists_finite_monitors_small` is the statement for RC and session 0.
* `OneKey.not_finite`: a checker that is correct on all inputs of `OneKey` does not have a finite
  number of states. `OneKey.rc_not_finite` is the statement for RC and session 0.

The number of bits:

* `OneKey.factorial_le_two_pow_of_imp`: let a checker be correct for some level on `OneKey` or on
  a larger set. If it keeps its states on the inputs `u π` in `b` bits, then `N ! ≤ 2 ^ b`.
  The named special cases are `OneKey.factorial_le_two_pow`,
  `OneKey.factorial_le_two_pow_writerFirst`, `OneKey.factorial_le_two_pow_prefixResolved`, and
  `OneKey.factorial_le_two_pow_clean`.
* `OneKey.rc_factorial_le_two_pow`: the statement for RC and session 0.
* `OneKey.usesBits_u_of_imp`: a bit bound for a set that contains the small inputs of
  `OneKey.OneSession` is a bit bound for the inputs `u π`.
* `OneKey.usesBits_u`: each checker keeps its states on the inputs `u π` in `⌈log₂ (N !)⌉` bits.
* `OneKey.exists_monitors_usesBits`: for each level and each set of admissible inputs, a correct
  checker exists that keeps its states on the inputs `u π` in this number of bits.

The general lemma `half_mul_log_le_of_factorial_le` (in `Foundations/Counting.lean`) changes the
bound `N ! ≤ 2 ^ b` into `(N / 2) * Nat.log 2 (N / 2) ≤ b`.

The claims of `Targets.lean`:

* `OneKey.spaceLowerBound_oneKey`: the space lower bound holds for each level on `OneKey`.
  `OneKey.spaceLowerBound_writerFirst` and `OneKey.spaceLowerBound_clean` are the statements for
  larger sets of inputs.
-/

@[expose] public section

namespace IsolationMonitoring.OneKey

open History OnlineChecker
open scoped Nat

variable {N : ℕ} {π σ : Equiv.Perm (Fin N)}

/-! ### The family -/

/-- The values `0, …, N - 1` in the order of the permutation `π`. -/
def order (π : Equiv.Perm (Fin N)) : List ℕ := List.ofFn fun i => (π i : ℕ)

/-- Session 0 writes the values of `order π` to key 0, one write for each transaction. -/
def u (π : Equiv.Perm (Fin N)) : List (Arrival ℕ ℕ) := writes (order π)

theorem nodup_order (π : Equiv.Perm (Fin N)) : (order π).Nodup :=
  List.nodup_ofFn.mpr (Fin.val_injective.comp π.injective)

theorem mem_order (π : Equiv.Perm (Fin N)) {v : ℕ} : v ∈ order π ↔ v < N := by
  rw [order, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact (π i).isLt
  · intro hv
    exact ⟨π.symm ⟨v, hv⟩, by simp⟩

/-- The position of a value is its image under the inverse permutation. -/
theorem idxOf_order (π : Equiv.Perm (Fin N)) (v : Fin N) :
    (order π).idxOf (v : ℕ) = (π.symm v : ℕ) := by
  have h := (nodup_order π).idxOf_getElem (π.symm v : ℕ) (by simp [order])
  simpa [order] using h

/-- The value `v` is before `v'` if and only if its position is before the position of `v'`. -/
theorem ltOf_order {v v' : Fin N} : ltOf (order π) v v' ↔ π.symm v < π.symm v' := by
  rw [ltOf, idxOf_order, idxOf_order]
  exact ⟨fun h => h.2.2, fun h => ⟨(mem_order π).mpr v.isLt, (mem_order π).mpr v'.isLt, h⟩⟩

/-- Two different orders of the same values put some pair of values in different orders. -/
theorem exists_ltOf_of_ne (h : π ≠ σ) :
    ∃ v v' : Fin N, ltOf (order π) v v' ∧ ¬ ltOf (order σ) v v' := by
  by_contra hno
  push Not at hno
  have hmono : StrictMono fun i => σ.symm (π i) := by
    intro i j hij
    refine ltOf_order.mp (hno (π i) (π j) (ltOf_order.mpr ?_))
    simpa using hij
  exact h (Equiv.ext fun i => σ.symm_apply_eq.mp (hmono.apply_eq (x := i)))

/-! ### The size of the inputs -/

/-- The input `u π` has `N` arrivals. -/
@[simp] theorem length_u (π : Equiv.Perm (Fin N)) : (u π).length = N := by
  simp [u, writes, order]

/-- The input `u π` has `N` operations. -/
@[simp] theorem ops_u (π : Equiv.Perm (Fin N)) : (Params.ofTrace (u π)).ops = N := by
  change (ofTrace (u π)).numOps = N
  rw [numOps_ofTrace]
  simp [u, writes, order, writeTxn, Txn.size, Function.comp_def]

/-- The input `u π` is admissible, and it has at most one session. -/
theorem oneSession_u (π : Equiv.Perm (Fin N)) : OneSession (u π) :=
  oneSession_writes (nodup_order π)

/--
The input `l` has at most `N + 2` arrivals, at most `N + 3` operations, and no value larger than
`N`.
-/
def Small (N : ℕ) (l : List (Arrival ℕ ℕ)) : Prop :=
  l.length ≤ N + 2 ∧ (Params.ofTrace l).ops ≤ N + 3 ∧ ∀ a ∈ l, ∀ o ∈ a.txn.ops, o.val ≤ N

/-- Each prefix of a small input is small. -/
theorem Small.of_prefix {l₁ l₂ : List (Arrival ℕ ℕ)} (h : Small N l₂) (hp : l₁ <+: l₂) :
    Small N l₁ := by
  obtain ⟨hlen, hops, hval⟩ := h
  refine ⟨hp.length_le.trans hlen, ?_, fun a ha => hval a (hp.subset ha)⟩
  obtain ⟨r, rfl⟩ := hp
  rw [Params.ops_append] at hops
  omega

theorem val_le_of_mem_u {a : Arrival ℕ ℕ} (ha : a ∈ u π) : ∀ o ∈ a.txn.ops, o.val ≤ N := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
  intro o ho
  obtain rfl := List.mem_singleton.mp ho
  exact Nat.le_of_lt ((mem_order π).mp hv)

/-- The input `u π` is small. -/
theorem small_u (π : Equiv.Perm (Fin N)) : Small N (u π) :=
  ⟨by simp, by simp, fun _ ha => val_le_of_mem_u ha⟩

/-- For two values less than `N`, the input with the continuation for RC is small. -/
theorem small_rcCont (π : Equiv.Perm (Fin N)) (v v' : Fin N) : Small N (u π ++ rcCont v v') := by
  refine ⟨by simp [rcCont], by simp [Params.ops_append, rcCont, Txn.size], fun a ha => ?_⟩
  rcases List.mem_append.mp ha with ha | ha
  · exact val_le_of_mem_u ha
  · obtain rfl := List.mem_singleton.mp ha
    simp [Nat.le_of_lt v.isLt, Nat.le_of_lt v'.isLt]

/-- For two values less than `N` and the new value `N`, the input with the continuation for the
levels from RA to SER is small. -/
theorem small_raCont (π : Equiv.Perm (Fin N)) (v v' : Fin N) :
    Small N (u π ++ raCont v v' N) := by
  refine ⟨by simp [raCont], by simp [Params.ops_append, raCont, Txn.size], fun a ha => ?_⟩
  rcases List.mem_append.mp ha with ha | ha
  · exact val_le_of_mem_u ha
  · simp only [raCont, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [Nat.le_of_lt v.isLt, Nat.le_of_lt v'.isLt]

/-- The small inputs of `OneKey` are a finite set. -/
theorem finite_oneKey_small (N : ℕ) : {l | OneKey l ∧ Small N l}.Finite := by
  refine (finite_setOf_trace (Set.finite_singleton 0) (Set.finite_le_nat N) (N + 2) 2
    (N + 3)).subset ?_
  rintro l ⟨hl, hlen, hops, hval⟩
  refine ⟨hlen, fun a ha => ⟨(hl.2 a ha).1, ?_, fun o ho => ⟨(hl.2 a ha).2 o ho, hval a ha o ho⟩⟩⟩
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  rw [Params.ops_append, List.map_cons, List.sum_cons] at hops
  change a.txn.size ≤ N + 3
  omega

/-! ### The inputs are distinguishable -/

/--
**Read Committed.** Two different orders are distinguishable for RC. The admissible inputs are the
small inputs of `OneSession`.
-/
theorem rc_distinguishable_small (h : π ≠ σ) :
    Distinguishable .rc (fun l => OneSession l ∧ Small N l) (u π) (u σ) := by
  obtain ⟨v, v', hπ, hσ⟩ := exists_ltOf_of_ne h
  have hne : (v : ℕ) ≠ v' := fun e => ltOf_irrefl _ _ (e ▸ hπ)
  have hm : ∀ (τ : Equiv.Perm (Fin N)) (x : Fin N), (x : ℕ) ∈ order τ :=
    fun τ x => (mem_order τ).mpr x.isLt
  refine ⟨rcCont v v', ⟨oneSession_rcCont (nodup_order π) (hm π v) (hm π v'), small_rcCont π v v'⟩,
    ⟨oneSession_rcCont (nodup_order σ) (hm σ v) (hm σ v'), small_rcCont σ v v'⟩, fun hiff => ?_⟩
  rw [u, u, sat_rcCont_iff (nodup_order π) (hm π v) (hm π v') hne,
    sat_rcCont_iff (nodup_order σ) (hm σ v) (hm σ v') hne] at hiff
  exact hσ (hiff.mp hπ)

/--
Two different orders are distinguishable for each level. The admissible inputs are the small inputs
of `OneKey`.
-/
theorem distinguishable_small (I : Level) (h : π ≠ σ) :
    Distinguishable I (fun l => OneKey l ∧ Small N l) (u π) (u σ) := by
  by_cases hI : I = .rc
  · subst hI
    exact Targets.distinguishable_mono (fun l hl => ⟨hl.1.oneKey, hl.2⟩)
      (rc_distinguishable_small h)
  · have hra : .ra ≤ I := by
      cases I <;> first | exact absurd rfl hI | decide
    obtain ⟨v, v', hπ, hσ⟩ := exists_ltOf_of_ne h
    have hm : ∀ (τ : Equiv.Perm (Fin N)) (x : Fin N), (x : ℕ) ∈ order τ :=
      fun τ x => (mem_order τ).mpr x.isLt
    have hc : ∀ τ : Equiv.Perm (Fin N), N ∉ order τ :=
      fun τ hN => Nat.lt_irrefl N ((mem_order τ).mp hN)
    refine ⟨raCont v v' N,
      ⟨oneKey_raCont (nodup_order π) (hm π v) (hm π v') (hc π), small_raCont π v v'⟩,
      ⟨oneKey_raCont (nodup_order σ) (hm σ v) (hm σ v') (hc σ), small_raCont σ v v'⟩,
      fun hiff => ?_⟩
    rw [u, u, sat_raCont_iff hra (nodup_order π) (hm π v) (hm π v') (hc π),
      sat_raCont_iff hra (nodup_order σ) (hm σ v) (hm σ v') (hc σ)] at hiff
    exact hσ (hiff.mp hπ)

/-- **One key is sufficient.** Two different orders are distinguishable for each level. The
admissible inputs are the inputs of `OneKey`. -/
theorem distinguishable_of_ne (I : Level) {π σ : Equiv.Perm (Fin N)} (h : π ≠ σ) :
    Distinguishable I OneKey (u π) (u σ) :=
  Targets.distinguishable_mono (fun _ hl => hl.1) (distinguishable_small I h)

/--
**One key and one session are sufficient for RC.** Two different orders are distinguishable for RC.
The admissible inputs are the inputs of `OneSession`: they use session 0 only.
-/
theorem rc_distinguishable_of_ne {π σ : Equiv.Perm (Fin N)} (h : π ≠ σ) :
    Distinguishable .rc OneSession (u π) (u σ) :=
  Targets.distinguishable_mono (fun _ hl => hl.1) (rc_distinguishable_small h)

/-! ### Larger sets of admissible inputs -/

variable {C : OnlineChecker ℕ ℕ} {I : Level} {A : List (Arrival ℕ ℕ) → Prop} {b : ℕ}

/-- Two different orders are distinguishable for each level and for each set of admissible inputs
that contains the inputs of `OneKey`. -/
theorem distinguishable_of_imp (hA : ∀ l, OneKey l → A l) (I : Level) (h : π ≠ σ) :
    Distinguishable I A (u π) (u σ) :=
  Targets.distinguishable_mono hA (distinguishable_of_ne I h)

/-- Two different orders are distinguishable for each level on writer-first inputs. -/
theorem distinguishable_writerFirst (I : Level) (h : π ≠ σ) :
    Distinguishable I Admissible.writerFirst (u π) (u σ) :=
  distinguishable_of_imp (fun _ hl => hl.1) I h

/-- Two different orders are distinguishable for each level on the inputs with resolved reads in
each prefix. -/
theorem distinguishable_prefixResolved (I : Level) (h : π ≠ σ) :
    Distinguishable I Admissible.prefixResolved (u π) (u σ) :=
  distinguishable_of_imp (fun _ hl => hl.1.prefixResolved) I h

/-- Two different orders are distinguishable for each level on clean inputs. -/
theorem distinguishable_clean (I : Level) (h : π ≠ σ) :
    Distinguishable I Targets.Clean (u π) (u σ) :=
  distinguishable_of_imp (fun _ hl => hl.1.clean) I h

/-! ### The number of states -/

/--
Let the `N !` orders be distinguishable in pairs for the level `I` and the admissible inputs `A`.
Let a checker with a finite number of states be correct for `I` on `A`. Then it has `N !` states or
more.
-/
theorem factorial_le_card_of_distinguishable [Fintype C.State] (hC : C.Monitors I A)
    (hu : ∀ π σ : Equiv.Perm (Fin N), π ≠ σ → Distinguishable I A (u π) (u σ)) :
    N ! ≤ Fintype.card C.State := by
  have e : Equiv.Perm (Fin N) ≃ Fin (N !) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin])
  exact hC.card_le_of_distinguishable (fun i => u (e.symm i))
    fun i j hij => hu _ _ (e.symm.injective.ne hij)

/--
**The number of states.** Let a checker with a finite number of states be correct for some level on
the small inputs of `OneKey`. Then it has `N !` states or more. The theorem
`exists_finite_monitors_small` shows that a checker with these hypotheses exists.
-/
theorem factorial_le_card_small [Fintype C.State]
    (hC : C.Monitors I fun l => OneKey l ∧ Small N l) : N ! ≤ Fintype.card C.State :=
  factorial_le_card_of_distinguishable hC fun _ _ h => distinguishable_small I h

/--
Let a checker with a finite number of states be correct for RC on the small inputs of `OneSession`.
Then it has `N !` states or more. The theorem `rc_exists_finite_monitors_small` shows that a
checker with these hypotheses exists.
-/
theorem rc_factorial_le_card_small [Fintype C.State]
    (hC : C.Monitors .rc fun l => OneSession l ∧ Small N l) : N ! ≤ Fintype.card C.State :=
  factorial_le_card_of_distinguishable hC fun _ _ h => rc_distinguishable_small h

/-- For each level, a checker with a finite number of states is correct on the small inputs of
`OneKey`. -/
theorem exists_finite_monitors_small (I : Level) (N : ℕ) :
    ∃ C : OnlineChecker ℕ ℕ, Finite C.State ∧ C.Monitors I fun l => OneKey l ∧ Small N l :=
  exists_finite_monitors I (fun _ _ hp h => ⟨h.1.of_prefix hp, h.2.of_prefix hp⟩)
    (finite_oneKey_small N)

/-- For RC, a checker with a finite number of states is correct on the small inputs of
`OneSession`. -/
theorem rc_exists_finite_monitors_small (N : ℕ) :
    ∃ C : OnlineChecker ℕ ℕ, Finite C.State ∧
      C.Monitors .rc fun l => OneSession l ∧ Small N l := by
  obtain ⟨C, hfin, hC⟩ := exists_finite_monitors_small .rc N
  exact ⟨C, hfin, hC.mono fun _ hl => ⟨hl.1.oneKey, hl.2⟩⟩

/-- For RC, a checker that is correct on all inputs of `OneSession` does not have a finite number
of states. -/
theorem rc_not_finite (hC : C.Monitors .rc OneSession) : ¬ Finite C.State := by
  intro hfin
  have := Fintype.ofFinite C.State
  have h₁ := rc_factorial_le_card_small (N := Fintype.card C.State + 3)
    (hC.mono fun _ hl => hl.1)
  have h₂ := Nat.self_le_factorial (Fintype.card C.State + 3)
  omega

/-- A checker that is correct for some level on all inputs of `OneKey` does not have a finite
number of states. -/
theorem not_finite (hC : C.Monitors I OneKey) : ¬ Finite C.State := by
  intro hfin
  have := Fintype.ofFinite C.State
  have h₁ := factorial_le_card_small (N := Fintype.card C.State + 3) (hC.mono fun _ hl => hl.1)
  have h₂ := Nat.self_le_factorial (Fintype.card C.State + 3)
  omega

/-! ### The number of bits -/

/--
**The number of bits.** Let `A` contain the inputs of `OneKey`, and let a checker be correct for
some level on `A`. If the checker keeps its states on the inputs `u π` in `b` bits, then
`N ! ≤ 2 ^ b`. The checker can have an infinite number of states.
-/
theorem factorial_le_two_pow_of_imp (hA : ∀ l, OneKey l → A l) (hC : C.Monitors I A)
    (hb : C.UsesBits (fun l => ∃ π : Equiv.Perm (Fin N), l = u π) b) : N ! ≤ 2 ^ b := by
  simpa [Fintype.card_perm] using hC.card_le_two_pow_of_distinguishable u (fun π => ⟨π, rfl⟩)
    (fun _ _ h => distinguishable_of_imp hA I h) hb

/-- The statement `factorial_le_two_pow_of_imp` for the inputs of `OneKey`. -/
theorem factorial_le_two_pow (hC : C.Monitors I OneKey)
    (hb : C.UsesBits (fun l => ∃ π : Equiv.Perm (Fin N), l = u π) b) : N ! ≤ 2 ^ b :=
  factorial_le_two_pow_of_imp (fun _ hl => hl) hC hb

/-- The statement `factorial_le_two_pow_of_imp` for the writer-first inputs. -/
theorem factorial_le_two_pow_writerFirst (hC : C.Monitors I Admissible.writerFirst)
    (hb : C.UsesBits (fun l => ∃ π : Equiv.Perm (Fin N), l = u π) b) : N ! ≤ 2 ^ b :=
  factorial_le_two_pow_of_imp (fun _ hl => hl.1) hC hb

/-- The statement `factorial_le_two_pow_of_imp` for the inputs with resolved reads in each
prefix. -/
theorem factorial_le_two_pow_prefixResolved (hC : C.Monitors I Admissible.prefixResolved)
    (hb : C.UsesBits (fun l => ∃ π : Equiv.Perm (Fin N), l = u π) b) : N ! ≤ 2 ^ b :=
  factorial_le_two_pow_of_imp (fun _ hl => hl.1.prefixResolved) hC hb

/-- The statement `factorial_le_two_pow_of_imp` for the clean inputs. -/
theorem factorial_le_two_pow_clean (hC : C.Monitors I Targets.Clean)
    (hb : C.UsesBits (fun l => ∃ π : Equiv.Perm (Fin N), l = u π) b) : N ! ≤ 2 ^ b :=
  factorial_le_two_pow_of_imp (fun _ hl => hl.1.clean) hC hb

/-- Let a checker be correct for RC on the inputs of `OneSession`. If it keeps its states on the
inputs `u π` in `b` bits, then `N ! ≤ 2 ^ b`. -/
theorem rc_factorial_le_two_pow (hC : C.Monitors .rc OneSession)
    (hb : C.UsesBits (fun l => ∃ π : Equiv.Perm (Fin N), l = u π) b) : N ! ≤ 2 ^ b := by
  simpa [Fintype.card_perm] using hC.card_le_two_pow_of_distinguishable u (fun π => ⟨π, rfl⟩)
    (fun _ _ h => rc_distinguishable_of_ne h) hb

/--
Let `P` contain the small inputs of `OneSession`. If a checker keeps its states on `P` in `b` bits,
then it keeps its states on the inputs `u π` in `b` bits. For example, `P` can be the set of the
small inputs of `OneKey`.
-/
theorem usesBits_u_of_imp {P : List (Arrival ℕ ℕ) → Prop}
    (hP : ∀ l, OneSession l → Small N l → P l) (hb : C.UsesBits P b) :
    C.UsesBits (fun l => ∃ π : Equiv.Perm (Fin N), l = u π) b :=
  hb.mono fun _ ⟨π, h⟩ => h ▸ hP _ (oneSession_u π) (small_u π)

/-! ### The space lower bound -/

/--
**The space lower bound with one key.** The space lower bound holds for each level on the inputs of
`OneKey`. The proof uses the constant 1 and `2 ^ N` inputs `u π` with `N + 1` operations. This
family is a second family for the two claims of `Targets.lean`.
-/
theorem spaceLowerBound_oneKey (I : Level) : Targets.SpaceLowerBound I OneKey := by
  refine ⟨1, fun N => ?_⟩
  have e : Equiv.Perm (Fin (N + 1)) ≃ Fin ((N + 1)!) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin])
  have hle := two_pow_le_factorial_succ N
  refine ⟨fun i => u (e.symm (Fin.castLE hle i)), fun i => by simp, fun i j hij => ?_⟩
  exact distinguishable_of_ne I (e.symm.injective.ne ((Fin.castLE_injective hle).ne hij))

/-- The space lower bound for each level on writer-first inputs. The proof uses the family with
one key. -/
theorem spaceLowerBound_writerFirst (I : Level) :
    Targets.SpaceLowerBound I Admissible.writerFirst :=
  (spaceLowerBound_oneKey I).mono fun _ hl => hl.1

/--
The space lower bound for each level on clean inputs. The proof uses the family with one key. The
two claims of `Targets.lean` are special cases of this statement.
-/
theorem spaceLowerBound_clean (I : Level) : Targets.SpaceLowerBound I Targets.Clean :=
  (spaceLowerBound_oneKey I).mono fun _ hl => hl.1.clean

/-! ### The reverse writer order -/

/-- The next value `N` does not occur in the writer order. -/
theorem notMem_order (π : Equiv.Perm (Fin N)) : N ∉ order π :=
  fun h => Nat.lt_irrefl N ((mem_order π).mp h)

/-- Each value below `N` occurs in the reverse writer order. -/
theorem mem_reverse_order (π : Equiv.Perm (Fin N)) (x : Fin N) :
    x.val ∈ (order π).reverse :=
  List.mem_reverse.mpr ((mem_order π).mpr x.isLt)

/-- The position of `x` in the reverse writer order. -/
theorem idxOf_reverse_order (π : Equiv.Perm (Fin N)) (x : Fin N) :
    (order π).reverse.idxOf x.val = N - 1 - (π.symm x).val := by
  have hx : (π.symm x).val < (order π).length := by simp [order]
  have h := (List.nodup_reverse.mpr (nodup_order π)).idxOf_getElem
    ((order π).length - 1 - (π.symm x).val) (by rw [List.length_reverse]; omega)
  rw [← List.getElem_eq_getElem_reverse hx] at h
  simpa [order] using h

/-- A value is among the last `d` writes exactly when its suffix has length at most `d`. -/
theorem mem_take_reverse_order_iff {d : ℕ} (π : Equiv.Perm (Fin N)) (x : Fin N) :
    x.val ∈ (order π).reverse.take d ↔ N - (π.symm x).val ≤ d := by
  rw [List.mem_take_iff_idxOf_lt (mem_reverse_order π x), idxOf_reverse_order]
  have := (π.symm x).isLt
  omega

/-! ### Writer prefixes and their bit bound -/

/-- The prefixes that write the values below `N` to key 0 in all possible orders. -/
def writerPrefixes (N : ℕ) (l : List (Arrival ℕ ℕ)) : Prop :=
  ∃ π : Equiv.Perm (Fin N), l = u π

/-- The writer prefixes form a finite set for each `N`. -/
theorem finite_writerPrefixes (N : ℕ) : {l | writerPrefixes N l}.Finite := by
  simpa [writerPrefixes, Set.range, eq_comm] using Set.finite_range (u (N := N))

/--
Each checker keeps its states on the inputs `u π` in `⌈log₂ (N !)⌉` bits. This is the smallest
number `b` with `N ! ≤ 2 ^ b`.
-/
theorem usesBits_u (C : OnlineChecker ℕ ℕ) (N : ℕ) :
    C.UsesBits (writerPrefixes N) (Nat.clog 2 (N !)) := by
  refine C.usesBits_of_card_le u ?_
  rw [Fintype.card_perm, Fintype.card_fin]
  exact Nat.le_pow_clog (by decide) _

/--
For each level and each set `A` of admissible inputs, a correct checker exists that keeps its
states on the inputs `u π` in `⌈log₂ (N !)⌉` bits. Thus the hypotheses of
`factorial_le_two_pow_of_imp` and of `rc_factorial_le_two_pow` can hold.
-/
theorem exists_monitors_usesBits (I : Level) (A : List (Arrival ℕ ℕ) → Prop) (N : ℕ) :
    ∃ C : OnlineChecker ℕ ℕ, C.Monitors I A ∧
      C.UsesBits (fun l => ∃ π : Equiv.Perm (Fin N), l = u π) (Nat.clog 2 (N !)) :=
  ⟨(Reference.search I).rerun, (Reference.search_decides I).rerun_monitors.mono fun _ _ => trivial,
    usesBits_u _ N⟩

end IsolationMonitoring.OneKey
