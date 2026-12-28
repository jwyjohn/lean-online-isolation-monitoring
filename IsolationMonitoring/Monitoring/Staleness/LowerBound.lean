module

public import IsolationMonitoring.Monitoring.OneKey.Bound
public import IsolationMonitoring.Monitoring.SingleSession.StoreChecker
public import IsolationMonitoring.Monitoring.Staleness.Limits
public import Mathlib.Data.Set.Card

/-!
# The writer orders in a window of `d` versions

Let `π` permute `Fin N`. The prefix `OneKey.u π` writes the values below `N` to key 0.
For `x y : Fin N`, let `i` and `j` be their positions in `order π`. Positions start at zero.

## Exact conditions for arrival staleness

* `Window.stale_rcCont_iff` gives the condition for `u π ++ rcCont x y` in
  `Admissible.stale d`. Both `N - i ≤ d` and `N - j ≤ d` must hold.
* `Window.stale_raCont_iff` gives the condition for `u π ++ raCont x y c`.
  The value `c` must be new (`N ≤ c`). The two bounds are `N - i ≤ d` and `N + 1 - j ≤ d`.
  The first reader writes `c` before the second read. This write can remove the oldest
  version from the window. See `Window.raCont_two_writers`.
* `Window.orderProbe` uses `rcCont` for RC and `raCont` with `c = N` for RA through SER.
  For `2 ≤ N`, all probes with `x ≠ y` are admissible exactly when `orderProbeVersions I N ≤ d`.
  `Window.all_rcCont_stale_iff` gives `N ≤ d` for RC.
  `Window.all_raCont_stale_iff` gives `N < d` for RA through SER.

## Distinguishable prefixes

* `Window.sat_orderProbe_iff` shows that a probe with `x ≠ y` tests `i < j`.
* `Window.distinguishable_stale` distinguishes different orders if `orderProbeVersions I N ≤ d`.
* `Window.pairwise_orderProbe_iff` shows that this bound is necessary for these probes
  when `2 ≤ N`. Each pair of orders can use different read values.

## The number of states and bits

Let a checker be correct on `Admissible.stale d`. Let `orderProbeVersions I N ≤ d`.

* `Window.ncard_run_writerPrefixes` counts exactly `N !` states on `OneKey.writerPrefixes N`.
* `Window.factorial_le_two_pow_writerPrefixes_of_monitors_stale` gives `N ! ≤ 2 ^ b`
  for a code of `b` bits on any set that contains these prefixes.
* `Staleness.infinite_image_stale` shows that for `2 ≤ d` the checker reaches infinitely
  many states on the full input set. This theorem needs two different keys and infinitely many
  values. The finite count applies to the writer prefixes.

## A finite set of inputs

`Window.twoSessionInputs d V N` restricts `Admissible.stale d` to key 0 and session identifiers
0 and 1. Each input has at most two sessions, `N + 2` arrivals and `N + 3` operations in total.
Each value is below `V` and at most `N`. `Window.exists_finite_monitors_twoSessionInputs` gives
a correct finite checker on this set.

Let a checker be correct on this set. Let `orderProbeVersions I N ≤ min d V`.

* `Window.distinguishable_twoSessionInputs` distinguishes different orders on this set.
* `Window.factorial_le_card_twoSessionInputs` gives at least `N !` states for a finite checker.
* `Window.factorial_le_two_pow_of_monitors_twoSessionInputs` gives `N ! ≤ 2 ^ b` for a code
  of `b` bits on any set that contains `writerPrefixes N`.
* `Window.usesBits_writerPrefixes_iff` gives the exact threshold of `Nat.clog 2 (N !)` bits
  on `writerPrefixes N`. The general form `Window.usesBits_writerPrefixes_iff_of_distinguishable`
  applies to each set on which the orders are distinguishable and the checker is correct.

## Bounds in terms of the window

For `N = V = d`, `Window.rc_factorial_le_card` gives at least `d !` states for RC.
`Window.rc_factorial_le_two_pow_twoSessionInputs` gives `d ! ≤ 2 ^ b` for a code of `b` bits on
`writerPrefixes d`. The module `LowerBoundCausal` gives the same bounds for CC through SER with two
sessions.

For `1 ≤ d` and each level `I`, a finite checker that is correct on `Sessions.threeSessionInputs d`
needs at least `d !` states. The bit bound for all levels in `LowerBoundSessions` applies to
`Sessions.distinguishingPrefixes I d`. It is `d ! ≤ 2 ^ b`.

For `1 ≤ d`, `Window.factorial_sub_one_le_card` gives at least `(d - 1)!` states for all levels
on `twoSessionInputs d d (d - 1)`. `Window.factorial_sub_one_le_two_pow` gives `(d - 1)! ≤ 2 ^ b`
for a code of `b` bits on `writerPrefixes (d - 1)`. With correctness on `Admissible.stale d`,
`Window.factorial_sub_one_le_two_pow_of_monitors_stale` gives the same bound.
`Window.half_mul_log_le_bits_writerPrefixes` gives `m * Nat.log 2 m ≤ b` for `m = (d - 1) / 2` on
these prefixes. Division rounds down.

`Staleness.kept_run_le` bounds the length of the list `State.kept`. `Staleness.entries_run_le`
bounds the number of list entries. These theorems give no matching upper bound in bits for the
checker.
-/

@[expose] public section

namespace IsolationMonitoring.Staleness

open OnlineChecker

/-! ### States on all inputs with arrival staleness `d` -/

/--
For `2 ≤ d`, a correct checker reaches infinitely many states on `Admissible.stale d`.
The keys must include two different keys. The set of values must be infinite.
If the image were finite, a checker could keep only this image and one extra state.
Each prefix of an admissible input is admissible, so this checker would be correct.
-/
theorem infinite_image_stale {κ ν : Type} [DecidableEq κ] [DecidableEq ν]
    [Nontrivial κ] [Infinite ν] {I : Level} {d : ℕ} {C : OnlineChecker κ ν}
    (hd : 2 ≤ d) (hC : C.Monitors I (Admissible.stale d)) :
    (C.run '' {l | Admissible.stale d l}).Infinite := by
  classical
  intro hf
  let S := C.run '' {l | Admissible.stale d l}
  let pack (s : C.State) : Option S := if h : s ∈ S then some ⟨s, h⟩ else none
  let D : OnlineChecker κ ν :=
    { State := Option S
      init := pack C.init
      step s a := s.bind fun t => pack (C.step t.val a)
      verdict s := s.elim true fun t => C.verdict t.val }
  have hr (l) (hl : Admissible.stale d l) : D.run l = pack (C.run l) := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih =>
      have hp := hl.of_prefix (List.prefix_append _ _)
      have hs : C.run l ∈ S := ⟨l, hp, rfl⟩
      rw [run_concat, run_concat, ih hp]
      simp [D, pack, hs]
  have : Finite S := hf.to_subtype
  refine not_finite_state_of_monitors (I := I) hd D ?_ (inferInstanceAs (Finite (Option S)))
  intro l hl
  have hs : C.run l ∈ S := ⟨l, hl, rfl⟩
  rw [verdictAfter, hr l hl]
  simpa [D, pack, hs, verdictAfter] using hC l hl

namespace Window

open History OneKey
open scoped Nat

variable {N d V b : ℕ} {π σ : Equiv.Perm (Fin N)} {I : Level}
variable {C : OnlineChecker ℕ ℕ} {P : List (Arrival ℕ ℕ) → Prop}

/-! ### The writer prefixes -/

/-- The writer prefix uses only key 0 and values below `V` if `N ≤ V`. -/
theorem boundedInput_u (π : Equiv.Perm (Fin N)) (hv : N ≤ V) :
    SingleSession.BoundedInput 1 V (u π) := by
  intro a ha o ho
  obtain ⟨v, hm, rfl⟩ := List.mem_map.mp ha
  obtain rfl := List.mem_singleton.mp ho
  exact ⟨Nat.zero_lt_one, ((mem_order π).mp hm).trans_le hv⟩

/-- A writer prefix has no external reads. Thus it satisfies `Fresh d` for every `d`. -/
theorem fresh_u (π : Equiv.Perm (Fin N)) (d : ℕ) : Fresh d (u π) := by
  intro p a hp kv hkv
  have ha : a ∈ u π := hp.subset (by simp)
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
  exact absurd hkv (by simp)

/-- Each writer prefix has arrival staleness `d` for every `d`. -/
theorem stale_u (π : Equiv.Perm (Fin N)) (d : ℕ) : Admissible.stale d (u π) :=
  ⟨(oneSession_u π).1, fresh_u π d⟩

/-- The versions of key 0 occur in reverse writer order. -/
theorem versions_u (π : Equiv.Perm (Fin N)) : versions (u π) 0 = (order π).reverse := by
  simp [versions, u, writes, ← List.map_reverse, List.filterMap_map]

/-! ### The exact windows of the two probes -/

/-- The exact condition for `Fresh d` with the RC probe. Both reads use the window at the end of the
writer prefix. -/
theorem fresh_rcCont_iff (π : Equiv.Perm (Fin N)) (x y : Fin N) :
    Fresh d (u π ++ rcCont x y) ↔
      N - (π.symm x).val ≤ d ∧ N - (π.symm y).val ≤ d := by
  rw [rcCont, fresh_concat]
  simp [fresh_u, Txn.extReads, Txn.extReadsAux, versions_u, mem_take_reverse_order_iff]

/-- The exact condition for arrival staleness with the RC probe. -/
theorem stale_rcCont_iff (π : Equiv.Perm (Fin N)) (x y : Fin N) :
    Admissible.stale d (u π ++ rcCont x y) ↔
      N - (π.symm x).val ≤ d ∧ N - (π.symm y).val ≤ d := by
  have hw := (oneSession_rcCont (nodup_order π) ((mem_order π).mpr x.isLt)
    ((mem_order π).mpr y.isLt)).1
  exact (and_iff_right hw).trans (fresh_rcCont_iff π x y)

/-- The exact condition for `Fresh d` with `raCont x y c`, for a new value `c`. The version `c`
takes one place in the window before the second read. -/
theorem fresh_raCont_iff (π : Equiv.Perm (Fin N)) (x y : Fin N) {c : ℕ} (hc : N ≤ c) :
    Fresh d (u π ++ raCont x y c) ↔
      N - (π.symm x).val ≤ d ∧ N + 1 - (π.symm y).val ≤ d := by
  have hne : c ≠ y := Nat.ne_of_gt (y.isLt.trans_le hc)
  rw [raCont, List.append_cons, fresh_concat, fresh_concat]
  simp [fresh_u, Txn.extReads, Txn.extReadsAux, versions_concat, versions_u,
    Txn.lastWrite, Txn.bufAux, mem_take_reverse_order_iff,
    List.mem_take_iff_idxOf_lt (List.mem_cons_of_mem c (mem_reverse_order π y)),
    List.idxOf_cons_ne _ hne, idxOf_reverse_order]
  omega

/-- The exact condition for arrival staleness with `raCont x y c`: the value `c` is new, and both
bounds on the positions hold. -/
theorem stale_raCont_iff (π : Equiv.Perm (Fin N)) (x y : Fin N) (c : ℕ) :
    Admissible.stale d (u π ++ raCont x y c) ↔
      N ≤ c ∧ N - (π.symm x).val ≤ d ∧ N + 1 - (π.symm y).val ≤ d := by
  constructor
  · intro h
    have hc : N ≤ c := by
      by_contra! hlt
      obtain ⟨a, ha, hw⟩ := exists_mem_writes ((mem_order π).mpr hlt)
      have hd := h.1.1
      rw [raCont, List.append_cons, differentiated_ofTrace_concat_iff,
        differentiated_ofTrace_concat_iff] at hd
      exact hd.1.2 a ha 0 c hw (by simp [Txn.lastWrite, Txn.bufAux])
    exact ⟨hc, (fresh_raCont_iff π x y hc).mp h.2⟩
  · rintro ⟨hc, hxy⟩
    have hw := oneKey_raCont (nodup_order π) ((mem_order π).mpr x.isLt)
      ((mem_order π).mpr y.isLt) (show c ∉ order π by simp [mem_order, hc])
    exact ⟨hw.1, (fresh_raCont_iff π x y hc).mpr hxy⟩

/-- With two writers, the new version removes the oldest value from a window of size two. -/
theorem raCont_two_writers :
    Admissible.stale 2 (writes [0, 1] ++ raCont 0 1 2) ∧
    ¬ Admissible.stale 2 (writes [1, 0] ++ raCont 0 1 2) := by
  constructor
  · exact (stale_raCont_iff (d := 2) (Equiv.refl (Fin 2)) 0 1 2).mpr (by decide)
  · intro h
    exact absurd ((stale_raCont_iff (d := 2) (Equiv.swap (0 : Fin 2) 1) 0 1 2).mp h)
      (by decide)

/-- Let `2 ≤ N`. The bound `N ≤ d` is necessary and sufficient for this statement: for all writer
orders and all `x ≠ y`, the input with the RC probe has arrival staleness `d`. -/
theorem all_rcCont_stale_iff (hN : 2 ≤ N) :
    (∀ (π : Equiv.Perm (Fin N)) (x y : Fin N), x ≠ y →
      Admissible.stale d (u π ++ rcCont x y)) ↔ N ≤ d := by
  constructor
  · intro h
    have hu := h (Equiv.refl _) ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp)
    simpa using ((stale_rcCont_iff _ _ _).mp hu).2
  · exact fun hd π x y _ => (stale_rcCont_iff π x y).mpr (by omega)

/-- Let `2 ≤ N`. The bound `N < d` is necessary and sufficient for this statement: for all writer
orders and all `x ≠ y`, the input with the probe `raCont x y N` has arrival staleness `d`. The
window needs one more version than for RC. -/
theorem all_raCont_stale_iff (hN : 2 ≤ N) :
    (∀ (π : Equiv.Perm (Fin N)) (x y : Fin N), x ≠ y →
      Admissible.stale d (u π ++ raCont x y N)) ↔ N < d := by
  constructor
  · intro h
    have hu := h (Equiv.refl _) ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp)
    exact ((stale_raCont_iff _ _ _ _).mp hu).2.2
  · exact fun hd π x y _ => (stale_raCont_iff π x y N).mpr (by omega)

/-! ### The probes and the finite set of inputs -/

/-- The number of versions in the writer prefix and `orderProbe` together. -/
def orderProbeVersions (I : Level) (N : ℕ) : ℕ := if I = .rc then N else N + 1

/-- The probe that tests the order of two values for level `I`. -/
def orderProbe (I : Level) (x y : Fin N) : List (Arrival ℕ ℕ) :=
  if I = .rc then rcCont x y else raCont x y N

/--
Inputs with arrival staleness `d` on key 0. At most two sessions can occur, with identifiers
0 and 1 only. Each input has at most `N + 2` arrivals and `N + 3` operations in total.
Each value is below `V` and at most `N`.
-/
def twoSessionInputs (d V N : ℕ) (l : List (Arrival ℕ ℕ)) : Prop :=
  OneKey l ∧ Small N l ∧ Admissible.stale d l ∧ SingleSession.BoundedInput 1 V l

/-- The size and value bounds give a finite set of inputs. -/
theorem finite_twoSessionInputs (d V N : ℕ) : {l | twoSessionInputs d V N l}.Finite :=
  (finite_oneKey_small N).subset fun _ h => ⟨h.1, h.2.1⟩

/-- The writer prefixes belong to the finite set when `N ≤ V`. -/
theorem twoSessionInputs_u (π : Equiv.Perm (Fin N)) (hv : N ≤ V) :
    twoSessionInputs d V N (u π) :=
  ⟨(oneSession_u π).oneKey, small_u π, stale_u π d, boundedInput_u π hv⟩

/-- The RC probe stays within the bounds if `N ≤ min d V`. -/
theorem twoSessionInputs_rcCont (π : Equiv.Perm (Fin N)) (x y : Fin N) (hd : N ≤ d) (hv : N ≤ V) :
    twoSessionInputs d V N (u π ++ rcCont x y) := by
  refine ⟨(oneSession_rcCont (nodup_order π) ((mem_order π).mpr x.isLt)
    ((mem_order π).mpr y.isLt)).oneKey, small_rcCont π x y,
    (stale_rcCont_iff π x y).mpr (by omega), ?_⟩
  exact List.forall_mem_append.mpr ⟨boundedInput_u π hv,
    by simp [rcCont, x.isLt.trans_le hv, y.isLt.trans_le hv]⟩

/-- The probe for RA through SER stays within the bounds if `N < min d V`. -/
theorem twoSessionInputs_raCont (π : Equiv.Perm (Fin N)) (x y : Fin N) (hd : N < d) (hv : N < V) :
    twoSessionInputs d V N (u π ++ raCont x y N) := by
  have hk := oneKey_raCont (nodup_order π) ((mem_order π).mpr x.isLt)
    ((mem_order π).mpr y.isLt) (notMem_order π)
  have hs := small_raCont π x y
  refine ⟨hk, hs, (stale_raCont_iff π x y N).mpr (by omega), fun a ha o ho => ?_⟩
  exact ⟨by rw [(hk.2 a ha).2 o ho]; exact Nat.zero_lt_one, (hs.2.2 a ha o ho).trans_lt hv⟩

/-- Let the window and the value range contain all versions of the writer prefix and the probe. Then
the input with the probe is in `twoSessionInputs d V N`. -/
theorem twoSessionInputs_orderProbe (π : Equiv.Perm (Fin N)) (x y : Fin N)
    (hd : orderProbeVersions I N ≤ d) (hv : orderProbeVersions I N ≤ V) :
    twoSessionInputs d V N (u π ++ orderProbe I x y) := by
  by_cases hi : I = .rc
  · subst I
    exact twoSessionInputs_rcCont π x y hd hv
  · simp only [orderProbeVersions, orderProbe, ite_eq_right hi] at hd hv ⊢
    exact twoSessionInputs_raCont π x y hd hv

/-! ### Probes that distinguish writer orders -/

/-- For different read values, the verdict gives the order of the two writers. -/
theorem sat_orderProbe_iff (I : Level) (π : Equiv.Perm (Fin N)) {x y : Fin N} (hxy : x ≠ y) :
    ofTrace (u π ++ orderProbe I x y) ⊨ I ↔ π.symm x < π.symm y := by
  have hx := (mem_order π).mpr x.isLt
  have hy := (mem_order π).mpr y.isLt
  refine Iff.trans ?_ ltOf_order
  by_cases hi : I = .rc
  · subst I
    exact sat_rcCont_iff (nodup_order π) hx hy (Fin.val_ne_of_ne hxy)
  · rw [orderProbe, ite_eq_right hi]
    exact sat_raCont_iff (Level.ra_le_of_ne_rc hi) (nodup_order π) hx hy (notMem_order π)

/-- Let `orderProbeVersions I N ≤ d` and `orderProbeVersions I N ≤ V`. Then for two different
orders, some probe stays within the bounds and gives different verdicts. -/
theorem exists_distinguishing_orderProbe (hd : orderProbeVersions I N ≤ d)
    (hv : orderProbeVersions I N ≤ V) (hne : π ≠ σ) :
    ∃ x y : Fin N, x ≠ y ∧ twoSessionInputs d V N (u π ++ orderProbe I x y) ∧
      twoSessionInputs d V N (u σ ++ orderProbe I x y) ∧
      ¬ (ofTrace (u π ++ orderProbe I x y) ⊨ I ↔ ofTrace (u σ ++ orderProbe I x y) ⊨ I) := by
  obtain ⟨x, y, hπ, hσ⟩ := exists_ltOf_of_ne hne
  have hxy : x ≠ y := fun e => ltOf_irrefl _ _ (e ▸ hπ)
  refine ⟨x, y, hxy, twoSessionInputs_orderProbe π x y hd hv,
    twoSessionInputs_orderProbe σ x y hd hv, ?_⟩
  rw [sat_orderProbe_iff I π hxy, sat_orderProbe_iff I σ hxy]
  exact fun eq => hσ (ltOf_order.mpr (eq.mp (ltOf_order.mp hπ)))

/-- Two different orders are distinguishable on the finite set `twoSessionInputs d V N` if
`orderProbeVersions I N ≤ d` and `orderProbeVersions I N ≤ V`. -/
theorem distinguishable_twoSessionInputs (hd : orderProbeVersions I N ≤ d)
    (hv : orderProbeVersions I N ≤ V) (hne : π ≠ σ) :
    Distinguishable I (twoSessionInputs d V N) (u π) (u σ) := by
  obtain ⟨x, y, _, h⟩ := exists_distinguishing_orderProbe hd hv hne
  exact ⟨orderProbe I x y, h⟩

/-- Two different orders are distinguishable on `Admissible.stale d` if
`orderProbeVersions I N ≤ d`. -/
theorem distinguishable_stale (hd : orderProbeVersions I N ≤ d) (hne : π ≠ σ) :
    Distinguishable I (Admissible.stale d) (u π) (u σ) :=
  Targets.distinguishable_mono (fun _ h => h.2.2.1) (distinguishable_twoSessionInputs hd hd hne)

/-- Let the input with the probe have arrival staleness `d`, and let `j` be the position of `y`.
Then `orderProbeVersions I N - j ≤ d`, because the second read is after all writes of the
probe. -/
theorem second_read_le_of_stale {x y : Fin N}
    (h : Admissible.stale d (u π ++ orderProbe I x y)) :
    orderProbeVersions I N - (π.symm y).val ≤ d := by
  by_cases hi : I = .rc
  · subst I
    exact ((stale_rcCont_iff π x y).mp h).2
  · simp only [orderProbeVersions, orderProbe, ite_eq_right hi] at h ⊢
    exact ((stale_raCont_iff π x y N).mp h).2.2

/--
For `2 ≤ N`, the probes with arrival staleness `d` distinguish every pair of different orders
exactly when `orderProbeVersions I N ≤ d`. Each pair can use its own two different read values.
-/
theorem pairwise_orderProbe_iff (hN : 2 ≤ N) :
    (∀ π σ : Equiv.Perm (Fin N), π ≠ σ →
      ∃ x y : Fin N, x ≠ y ∧ Admissible.stale d (u π ++ orderProbe I x y) ∧
        Admissible.stale d (u σ ++ orderProbe I x y) ∧
        ¬ (ofTrace (u π ++ orderProbe I x y) ⊨ I ↔ ofTrace (u σ ++ orderProbe I x y) ⊨ I))
      ↔ orderProbeVersions I N ≤ d := by
  constructor
  · intro h
    -- Exchange the first two writers. Each is the oldest writer in one order.
    let a : Fin N := ⟨0, by omega⟩
    let b : Fin N := ⟨1, by omega⟩
    have hne : Equiv.refl (Fin N) ≠ Equiv.swap a b :=
      fun he => (show a ≠ b by simp [a, b]) (Equiv.swap_eq_refl_iff.mp he.symm)
    obtain ⟨x, y, hxy, hl, hr, diff⟩ := h _ _ hne
    have hy := second_read_le_of_stale hl
    have hz := second_read_le_of_stale hr
    have ha : a.val = 0 := rfl
    have hb : b.val = 1 := rfl
    by_contra hd
    -- A shorter window excludes both of these writers from the second read.
    apply diff
    rw [sat_orderProbe_iff _ _ hxy, sat_orderProbe_iff _ _ hxy]
    simp only [Equiv.symm_swap, Equiv.swap_apply_def, Equiv.refl_symm,
      Equiv.refl_apply] at hy hz ⊢
    split_ifs at hz ⊢ <;> omega
  · intro hd π σ hne
    obtain ⟨x, y, hxy, hl, hr, diff⟩ := exists_distinguishing_orderProbe hd hd hne
    exact ⟨x, y, hxy, hl.2.2.1, hr.2.2.1, diff⟩

/-! ### The number of states and bits -/

/-- Let `orderProbeVersions I N ≤ d` and `orderProbeVersions I N ≤ V`. Then a checker that is
correct on `twoSessionInputs d V N` maps different writer orders to different states. -/
theorem injective_run_u (hd : orderProbeVersions I N ≤ d) (hv : orderProbeVersions I N ≤ V)
    (hC : C.Monitors I (twoSessionInputs d V N)) :
    Function.Injective (fun π : Equiv.Perm (Fin N) => C.run (u π)) :=
  hC.injective_run_of_distinguishable u fun _ _ h => distinguishable_twoSessionInputs hd hv h

/-- For each level, a correct checker with a finite number of states exists on this set. -/
theorem exists_finite_monitors_twoSessionInputs (I : Level) (d V N : ℕ) :
    ∃ C : OnlineChecker ℕ ℕ, Finite C.State ∧ C.Monitors I (twoSessionInputs d V N) := by
  obtain ⟨C, hfin, hC⟩ := exists_finite_monitors_small I N
  exact ⟨C, hfin, hC.mono fun _ h => ⟨h.1, h.2.1⟩⟩

/-- Let `orderProbeVersions I N ≤ d` and `orderProbeVersions I N ≤ V`. Then a checker with a finite
number of states that is correct on `twoSessionInputs d V N` has at least `N !` states. -/
theorem factorial_le_card_twoSessionInputs [Fintype C.State] (hd : orderProbeVersions I N ≤ d)
    (hv : orderProbeVersions I N ≤ V) (hC : C.Monitors I (twoSessionInputs d V N)) :
    N ! ≤ Fintype.card C.State :=
  factorial_le_card_of_distinguishable hC fun _ _ h => distinguishable_twoSessionInputs hd hv h

/-- Let `orderProbeVersions I N ≤ d` and `orderProbeVersions I N ≤ V`, and let a checker be correct
on `twoSessionInputs d V N`. If it keeps its states on a set `P` that contains the writer prefixes
in `b` bits, then `N ! ≤ 2 ^ b`. -/
theorem factorial_le_two_pow_of_monitors_twoSessionInputs (hd : orderProbeVersions I N ≤ d)
    (hv : orderProbeVersions I N ≤ V) (hP : ∀ π : Equiv.Perm (Fin N), P (u π))
    (hC : C.Monitors I (twoSessionInputs d V N)) (hb : C.UsesBits P b) : N ! ≤ 2 ^ b := by
  simpa [Fintype.card_perm] using hC.card_le_two_pow_of_distinguishable u hP
    (fun _ _ h => distinguishable_twoSessionInputs hd hv h) hb

/-- Let a checker be correct on a set `P`, and let the writer orders be distinguishable in pairs on
`P`. Then `b` bits suffice on `writerPrefixes N` exactly when `N ! ≤ 2 ^ b`. -/
theorem usesBits_writerPrefixes_iff_of_distinguishable (hC : C.Monitors I P)
    (hu : ∀ π σ : Equiv.Perm (Fin N), π ≠ σ → Distinguishable I P (u π) (u σ)) :
    C.UsesBits (writerPrefixes N) b ↔ N ! ≤ 2 ^ b := by
  refine ⟨fun hb => ?_, fun hb => (usesBits_u C N).mono_bits (Nat.clog_le_of_le_pow hb)⟩
  simpa [Fintype.card_perm] using hC.card_le_two_pow_of_distinguishable u
    (fun π => ⟨π, rfl⟩) hu hb

/-- Let `orderProbeVersions I N ≤ d` and `orderProbeVersions I N ≤ V`, and let a checker be correct
on `twoSessionInputs d V N`. Then its smallest number of bits on `writerPrefixes N` is
`Nat.clog 2 (N !)`. -/
theorem usesBits_writerPrefixes_iff (hd : orderProbeVersions I N ≤ d)
    (hv : orderProbeVersions I N ≤ V) (hC : C.Monitors I (twoSessionInputs d V N)) :
    C.UsesBits (writerPrefixes N) b ↔ Nat.clog 2 (N !) ≤ b := by
  rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
  exact usesBits_writerPrefixes_iff_of_distinguishable hC fun _ _ h =>
    distinguishable_twoSessionInputs hd hv h

/--
Let `orderProbeVersions I N ≤ d`, and let a checker be correct on `Admissible.stale d`. Then it
reaches exactly `N !` states on the finite family of writer prefixes. For `2 ≤ d`, it reaches
infinitely many states on all of `Admissible.stale d`. Thus the finite count applies only to the
family. See `Staleness.infinite_image_stale`.
-/
theorem ncard_run_writerPrefixes (hd : orderProbeVersions I N ≤ d)
    (hC : C.Monitors I (Admissible.stale d)) :
    (C.run '' {l | writerPrefixes N l}).ncard = N ! := by
  have hi := injective_run_u hd hd (hC.mono fun _ h => h.2.2.1)
  have h := Set.ncard_range_of_injective hi
  rw [Set.range_comp', Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h
  simpa [writerPrefixes, Set.range, eq_comm] using h

/-- Let `orderProbeVersions I N ≤ d`, and let a checker be correct on `Admissible.stale d`. Then
each finite set that contains all its states on the writer prefixes has at least `N !` members. -/
theorem factorial_le_ncard_of_writerPrefixes_subset (hd : orderProbeVersions I N ≤ d)
    (hC : C.Monitors I (Admissible.stale d)) {S : Set C.State} (hS : S.Finite)
    (h : C.run '' {l | writerPrefixes N l} ⊆ S) : N ! ≤ S.ncard :=
  (ncard_run_writerPrefixes hd hC).symm.trans_le (Set.ncard_le_ncard h hS)

/-- Let `orderProbeVersions I N ≤ d`, and let a checker be correct on `Admissible.stale d`. If it
keeps its states on a set `P` that contains the writer prefixes in `b` bits, then `N ! ≤ 2 ^ b`. -/
theorem factorial_le_two_pow_writerPrefixes_of_monitors_stale (hd : orderProbeVersions I N ≤ d)
    (hP : ∀ π : Equiv.Perm (Fin N), P (u π)) (hC : C.Monitors I (Admissible.stale d))
    (hb : C.UsesBits P b) : N ! ≤ 2 ^ b :=
  factorial_le_two_pow_of_monitors_twoSessionInputs hd hd hP (hC.mono fun _ h => h.2.2.1) hb

/-! ### Bounds in terms of the window -/

/-- A positive window contains the versions of each probe with `d - 1` initial writers. -/
theorem orderProbeVersions_sub_one_le (I : Level) (hd : 1 ≤ d) :
    orderProbeVersions I (d - 1) ≤ d := by
  unfold orderProbeVersions
  split <;> omega

/-- Let `1 ≤ d`. For each level, a checker with a finite number of states that is correct on
`twoSessionInputs d d (d - 1)` has at least `(d - 1)!` states. -/
theorem factorial_sub_one_le_card [Fintype C.State] (hd : 1 ≤ d)
    (hC : C.Monitors I (twoSessionInputs d d (d - 1))) : (d - 1)! ≤ Fintype.card C.State :=
  factorial_le_card_twoSessionInputs (orderProbeVersions_sub_one_le I hd)
    (orderProbeVersions_sub_one_le I hd) hC

/-- Let `1 ≤ d`, and let a checker be correct for some level on `twoSessionInputs d d (d - 1)`. If
it keeps its states on the prefixes with `d - 1` writers in `b` bits, then `(d - 1)! ≤ 2 ^ b`. -/
theorem factorial_sub_one_le_two_pow (hd : 1 ≤ d)
    (hC : C.Monitors I (twoSessionInputs d d (d - 1)))
    (hb : C.UsesBits (writerPrefixes (d - 1)) b) : (d - 1)! ≤ 2 ^ b :=
  factorial_le_two_pow_of_monitors_twoSessionInputs (orderProbeVersions_sub_one_le I hd)
    (orderProbeVersions_sub_one_le I hd) (fun π => ⟨π, rfl⟩) hC hb

/-- For `1 ≤ d`, the bound of `factorial_sub_one_le_two_pow` also holds for a checker that is
correct on `Admissible.stale d`. -/
theorem factorial_sub_one_le_two_pow_of_monitors_stale (hd : 1 ≤ d)
    (hC : C.Monitors I (Admissible.stale d)) (hb : C.UsesBits (writerPrefixes (d - 1)) b) :
    (d - 1)! ≤ 2 ^ b :=
  factorial_sub_one_le_two_pow hd (hC.mono fun _ h => h.2.2.1) hb

/-- Let `1 ≤ d`, and let a checker be correct on `twoSessionInputs d d (d - 1)`. For
`m = (d - 1) / 2`, it needs at least `m * Nat.log 2 m` bits on the prefixes with `d - 1`
writers. -/
theorem half_mul_log_le_bits_writerPrefixes (hd : 1 ≤ d)
    (hC : C.Monitors I (twoSessionInputs d d (d - 1)))
    (hb : C.UsesBits (writerPrefixes (d - 1)) b) :
    (d - 1) / 2 * Nat.log 2 ((d - 1) / 2) ≤ b :=
  half_mul_log_le_of_factorial_le (factorial_sub_one_le_two_pow hd hC hb)

/-- For RC, the probe can use all `d` writers. Thus a checker with a finite number of states that is
correct for RC on `twoSessionInputs d d d` has at least `d !` states. -/
theorem rc_factorial_le_card [Fintype C.State] (hC : C.Monitors .rc (twoSessionInputs d d d)) :
    d ! ≤ Fintype.card C.State :=
  factorial_le_card_twoSessionInputs (I := .rc) (N := d) (d := d) (V := d) le_rfl le_rfl hC

/-- Let a checker be correct for RC on `twoSessionInputs d d d`. If it keeps its states on the
prefixes with `d` writers in `b` bits, then `d ! ≤ 2 ^ b`. -/
theorem rc_factorial_le_two_pow_twoSessionInputs (hC : C.Monitors .rc (twoSessionInputs d d d))
    (hb : C.UsesBits (writerPrefixes d) b) : d ! ≤ 2 ^ b :=
  factorial_le_two_pow_of_monitors_twoSessionInputs (I := .rc) (N := d) (d := d) (V := d)
    le_rfl le_rfl (fun π => ⟨π, rfl⟩) hC hb

end Window

end IsolationMonitoring.Staleness
