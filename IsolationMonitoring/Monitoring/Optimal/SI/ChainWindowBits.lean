module

public import IsolationMonitoring.Monitoring.Optimal.SI.ChainWindowCorrect
public import IsolationMonitoring.Monitoring.Optimal.Versions
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring

/-!
# A finite code for the one-key chain window checker

This file defines the one-key input class and a finite description of a window
state. The description stores the window, sessions, version entries, current
entries, chain lengths and the order relation on interface roots.

## Main definitions

* `Within` limits staleness, session identifiers and values.
* `Code` is a finite type for descriptions of bounded states.
* `bits d V S` is the number of bits of the code used by `usesBits`.
* `describe` maps a checker state to its description.

## Main statements

* `code_card` bounds the finite description type.
* `usesBits` gives the bit bound for the checker.
* `bits_le` gives the fixed-limit form of the bound.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SI.ChainWindow

open History Staleness
open Optimal.SI.OneKey

variable {d V S : ℕ} {l : List (Arrival Unit ℕ)}

/-- Inputs of `Admissible.stale d` with one key, values below `V` and sessions below `S`. -/
def Within (d V S : ℕ) (l : List (Arrival Unit ℕ)) : Prop :=
  Admissible.stale d l ∧
    ∀ a ∈ l, a.sid < S ∧ ∀ o ∈ a.txn.ops, o.val < V

instance (d V S : ℕ) (l : List (Arrival Unit ℕ)) : Decidable (Within d V S l) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A finite description of a one-key window state. -/
abbrev Code (d V S : ℕ) :=
  (Fin d → Option (Fin V)) ×
    (Fin S → Option (Fin S)) ×
      (Fin d → Option (Fin V × Fin V)) ×
        (Fin S → Option (Fin V × Fin V)) ×
          (Fin (d + S) → Option (Fin V)) ×
            (Fin (d + S) → Fin (d + S) → Bool)

/-- The number of bits of the code used by `usesBits` for bounded states. -/
def bits (d V S : ℕ) : ℕ :=
  1 + (4 * d + 3 * S) * Nat.clog 2 (V + 1) +
    S * Nat.clog 2 (S + 1) + (d + S) ^ 2

/-- Convert a natural number to a bounded finite value. -/
def toFin (n N : ℕ) : Option (Fin N) :=
  if h : n < N then some ⟨n, h⟩ else none

/-- Convert an optional pair of natural numbers to bounded values. -/
def pairCode (V : ℕ) (x : Option (ℕ × ℕ)) : Option (Fin V × Fin V) :=
  x.bind fun y => (toFin y.1 V).bind fun r => (toFin y.2 V).map fun i => (r, i)

/-- Convert a list to an array of optional bounded entries. -/
def listCode (N V : ℕ) (xs : List ℕ) : Fin N → Option (Fin V) :=
  fun i => (xs[i.val]?).bind (toFin · V)

/-- Find the root at one window or session interface position. -/
def rootAt (d S : ℕ) (p : State (ν := ℕ)) (i : Fin (d + S)) : Option ℕ :=
  if _ : i.val < d then
    (p.window[i.val]?).bind fun v => (p.core.ver v).map Prod.fst
  else
    (p.sessions[i.val - d]?).bind fun s => (p.core.cur s).map Prod.fst

/-- Convert a positive chain length to its predecessor index. -/
def lenCode (V n : ℕ) : Option (Fin V) :=
  if _ : 0 < n then toFin (n - 1) V else none

/-- Describe one state by the finite tables in `Code`. -/
def stateCode (d V S : ℕ) (p : State (ν := ℕ)) : Code d V S :=
  (listCode d V p.window,
    listCode S S p.sessions,
    fun i => (p.window[i.val]?).bind fun v => pairCode V (p.core.ver v),
    fun i => (p.sessions[i.val]?).bind fun s => pairCode V (p.core.cur s),
    fun i => (rootAt d S p i).bind fun r => lenCode V (p.core.len r),
    fun i j => ((rootAt d S p i).bind fun r =>
      (rootAt d S p j).map fun q => p.core.before r q).getD false)

/-- Describe a checker state, with `none` for a rejected run. -/
def describe (d V S : ℕ) : Option (State (ν := ℕ)) → Option (Code d V S)
  | none => none
  | some p => some (stateCode d V S p)

/-- The number of descriptions, plus one rejected state, is at most `2 ^ bits d V S`. -/
theorem code_card (d V S : ℕ) :
    Fintype.card (Option (Code d V S)) ≤ 2 ^ bits d V S := by
  let q := Nat.clog 2 (V + 1)
  let r := Nat.clog 2 (S + 1)
  have hv : V + 1 ≤ 2 ^ q := Nat.le_pow_clog Nat.one_lt_two _
  have hs : S + 1 ≤ 2 ^ r := Nat.le_pow_clog Nat.one_lt_two _
  have hv2 : 1 + V ^ 2 ≤ 2 ^ (2 * q) := by
    calc
      1 + V ^ 2 ≤ (V + 1) ^ 2 := by
        simp only [pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      _ ≤ (2 ^ q) ^ 2 := Nat.pow_le_pow_left hv 2
      _ = 2 ^ (2 * q) := by simpa [Nat.mul_comm] using (Nat.pow_mul 2 q 2).symm
  have hpow (x e : ℕ) (h : x ≤ 2 ^ e) (n : ℕ) :
      x ^ n ≤ 2 ^ (n * e) := by
    calc
      x ^ n ≤ (2 ^ e) ^ n := Nat.pow_le_pow_left h _
      _ = 2 ^ (n * e) := by
        rw [← Nat.pow_mul]
        simp [Nat.mul_comm]
  have hwin := hpow (V + 1) q hv d
  have hsess := hpow (S + 1) r hs S
  have hv2' : V * V + 1 ≤ 2 ^ (2 * q) := by
    simpa [pow_two, Nat.add_comm] using hv2
  have hver := hpow (V * V + 1) (2 * q) hv2' d
  have hcur := hpow (V * V + 1) (2 * q) hv2' S
  have hend := hpow (V + 1) q hv (d + S)
  simp only [Code, Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]
  have hprod :
      (V + 1) ^ d * ((S + 1) ^ S * ((V * V + 1) ^ d *
        ((V * V + 1) ^ S * ((V + 1) ^ (d + S) *
          (2 ^ (d + S)) ^ (d + S))))) ≤
        2 ^ (d * q + S * r + d * (2 * q) + S * (2 * q) +
          (d + S) * q + (d + S) ^ 2) := by
    calc
      _ ≤ 2 ^ (d * q) * (2 ^ (S * r) * (2 ^ (d * (2 * q)) *
          (2 ^ (S * (2 * q)) * (2 ^ ((d + S) * q) *
            (2 ^ (d + S)) ^ (d + S))))) := by
        exact Nat.mul_le_mul hwin (Nat.mul_le_mul hsess (Nat.mul_le_mul hver
          (Nat.mul_le_mul hcur (Nat.mul_le_mul hend le_rfl))))
      _ = _ := by
        rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add,
          ← Nat.pow_add, ← Nat.pow_add]
        congr 1
        ring
  have he : d * q + S * r + d * (2 * q) + S * (2 * q) +
      (d + S) * q + (d + S) ^ 2 + 1 = bits d V S := by
    simp [bits, q, r]
    ring
  rw [← he, Nat.pow_succ]
  exact (Nat.add_le_add_right hprod 1).trans (by
    have hp := Nat.two_pow_pos (d * q + S * r + d * (2 * q) + S * (2 * q) +
      (d + S) * q + (d + S) ^ 2)
    omega)

private theorem toFin_eq_some {n N : ℕ} (h : n < N) : toFin n N = some ⟨n, h⟩ := by
  simp [toFin, h]

private theorem pairCode_eq_some {V x y : ℕ} (hx : x < V) (hy : y < V) :
    pairCode V (some (x, y)) = some (⟨x, hx⟩, ⟨y, hy⟩) := by
  simp [pairCode, toFin, hx, hy]

private theorem pairCode_inj {V : ℕ} {x y : ℕ × ℕ}
    (hx : x.1 < V ∧ x.2 < V) (hy : y.1 < V ∧ y.2 < V)
    (he : pairCode V (some x) = pairCode V (some y)) : x = y := by
  rw [pairCode_eq_some (V := V) hx.1 hx.2,
    pairCode_eq_some (V := V) hy.1 hy.2] at he
  have hp := Option.some.inj he
  obtain ⟨hp, hq⟩ := Prod.mk.inj hp
  apply Prod.ext
  · exact congrArg Fin.val hp
  · exact congrArg Fin.val hq

private theorem pairCode_option_inj {V : ℕ} {x y : Option (ℕ × ℕ)}
    (hx : ∀ z, x = some z → z.1 < V ∧ z.2 < V)
    (hy : ∀ z, y = some z → z.1 < V ∧ z.2 < V)
    (he : pairCode V x = pairCode V y) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y =>
      have h := pairCode_eq_some (V := V) (hy y rfl).1 (hy y rfl).2
      rw [h] at he
      cases he
  | some x =>
    cases y with
    | none =>
      have h := pairCode_eq_some (V := V) (hx x rfl).1 (hx x rfl).2
      rw [h] at he
      cases he
    | some y =>
      exact congrArg some (pairCode_inj
        (⟨(hx x rfl).1, (hx x rfl).2⟩)
        (⟨(hy y rfl).1, (hy y rfl).2⟩) he)

private theorem lenCode_inj {V n m : ℕ} (hn : n ≤ V) (hm : m ≤ V)
    (he : lenCode V n = lenCode V m) : n = m := by
  cases n with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      simp [lenCode, toFin] at he
      omega
  | succ n =>
    cases m with
    | zero =>
      simp [lenCode, toFin] at he
      omega
    | succ m =>
      have hn' : n < V := by omega
      have hm' : m < V := by omega
      simp [lenCode, toFin, hn', hm'] at he
      omega

private theorem value_lt (h : Within d V S l) {v : ℕ} (hv : v ∈ versions l ()) : v < V := by
  obtain ⟨a, ha, hw⟩ := mem_versions.mp hv
  exact (h.2 a ha).2 _ (Txn.mem_ops_of_lastWrite hw)

private theorem session_lt (h : Within d V S l) {s : ℕ} (hs : s ∈ sessionIds l) :
    s < S := by
  have hs' : s ∈ l.map Arrival.sid := by
    simpa [sessionIds] using hs
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs'
  exact (h.2 a ha).1

private theorem versions_card_le (h : Within d V S l) :
    (versions l ()).toFinset.card ≤ V := by
  apply (Finset.card_le_card ?_).trans (Finset.card_range V).le
  intro v hv
  exact Finset.mem_range.mpr (value_lt h (List.mem_toFinset.mp hv))

private theorem listCode_inj {N V : ℕ} {xs ys : List ℕ}
    (hx : xs.length ≤ N) (hy : ys.length ≤ N)
    (hxs : ∀ v ∈ xs, v < V) (hys : ∀ v ∈ ys, v < V)
    (he : listCode N V xs = listCode N V ys) : xs = ys := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < N
  · let j : Fin N := ⟨i, hi⟩
    have hc := congrFun he j
    simp only [listCode, j] at hc
    cases hxi : xs[i]? with
    | none =>
      have hyi : ys[i]? = none := by
        cases hy : ys[i]? with
        | none => rfl
        | some y =>
          have hfy : y < V := hys y (List.mem_of_getElem? hy)
          simp [hxi, hy, toFin, hfy] at hc
      simp [hyi]
    | some x =>
      have hfx : x < V := hxs x (List.mem_of_getElem? hxi)
      have hyi : ys[i]? = some x := by
        cases hy : ys[i]? with
        | none => simp [hxi, hy, toFin, hfx] at hc
        | some y =>
          have hfy : y < V := hys y (List.mem_of_getElem? hy)
          have ey : y = x := by
            simpa [hxi, hy, toFin, hfx, hfy] using hc.symm
          simpa [hy] using congrArg some ey
      simp [hyi]
  · have hxi : xs[i]? = none := by
      rw [List.getElem?_eq_none]
      omega
    have hyi : ys[i]? = none := by
      rw [List.getElem?_eq_none]
      omega
    simp [hyi]
    omega

private theorem state_repr {d V S : ℕ} {l : List (Arrival Unit ℕ)}
    {p : State (ν := ℕ)} (h : Within d V S l)
    (hr : (checker d).run l = some p) :
    ∃ σ, (OneKey.checker ℕ).run l = some σ ∧
      p = ⟨sessionIds l, (versions l ()).take d,
        restrict ((versions l ()).take d) (sessionIds l) σ⟩ ∧
      σ.WF ∧ σ.versions.keys = (versions l ()).toFinset ∧
      σ.versions.keys.card ≤ V := by
  have he := run_eq_restrict d l h.1
  rw [hr] at he
  cases hf : (OneKey.checker ℕ).run l with
  | none => simp [expectedState, hf] at he
  | some σ =>
    refine ⟨σ, rfl, ?_, OneKey.wf_run h.1.1.noLateWriter hf, ?_, ?_⟩
    · rw [expectedState, hf] at he
      exact Option.some.inj he
    · exact (OneKey.state_size h.1.1.noLateWriter hf).1
    · rw [(OneKey.state_size h.1.1.noLateWriter hf).1]
      exact versions_card_le h

private theorem window_values {d V S : ℕ} {l : List (Arrival Unit ℕ)}
    {p : State (ν := ℕ)} (h : Within d V S l)
    (hr : (checker d).run l = some p) :
    p.window.length ≤ d ∧ ∀ v ∈ p.window, v < V := by
  obtain ⟨_, _, hp, _, _, _⟩ := state_repr h hr
  subst p
  constructor
  · exact List.length_take_le _ _
  · intro v hv
    exact value_lt h (List.mem_of_mem_take hv)

private theorem session_values {d V S : ℕ} {l : List (Arrival Unit ℕ)}
    {p : State (ν := ℕ)} (h : Within d V S l)
    (hr : (checker d).run l = some p) :
    p.sessions.length ≤ S ∧ ∀ s ∈ p.sessions, s < S := by
  obtain ⟨_, _, hp, _, _, _⟩ := state_repr h hr
  subst p
  constructor
  · rw [sessionIds, ← List.toFinset_card_of_nodup (List.nodup_dedup _)]
    apply (Finset.card_le_card ?_).trans (Finset.card_range S).le
    intro s hs
    exact Finset.mem_range.mpr (session_lt h (List.mem_toFinset.mp hs))
  · intro s hs
    exact session_lt h (by simpa [sessionIds] using hs)

private theorem full_entry_bounds {V : ℕ} {l : List (Arrival Unit ℕ)}
    {σ : Core ℕ} (h : Within d V S l)
    (hr : (OneKey.checker ℕ).run l = some σ) {v r i : ℕ}
    (hv : σ.ver v = some (r, i)) : v < V ∧ r < V ∧ i < V := by
  have hwf := OneKey.wf_run h.1.1.noLateWriter hr
  have hsize := OneKey.state_size h.1.1.noLateWriter hr
  have hkeys : σ.versions.keys = (versions l ()).toFinset := hsize.1
  have hvkey : v ∈ σ.versions.keys :=
    Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hv)
  have hvvers : v ∈ versions l () := by
    rw [hkeys] at hvkey
    exact List.mem_toFinset.mp hvkey
  have hroot := hwf.ver_root_some hv
  have hrkey : r ∈ σ.versions.keys :=
    Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hroot)
  have hrvers : r ∈ versions l () := by
    rw [hkeys] at hrkey
    exact List.mem_toFinset.mp hrkey
  have hcount : σ.versions.keys.card ≤ V := by
    rw [hkeys]
    exact versions_card_le h
  exact ⟨value_lt h hvvers, value_lt h hrvers,
    (Nat.lt_of_lt_of_le (hwf.ver_lt_len hv) (hwf.len_le r)).trans_le hcount⟩

private theorem core_ver_bounds {d V S : ℕ} {l : List (Arrival Unit ℕ)}
    {p : State (ν := ℕ)} (h : Within d V S l)
    (hr : (checker d).run l = some p) {v r i : ℕ}
    (hv : p.core.ver v = some (r, i)) : v < V ∧ r < V ∧ i < V := by
  obtain ⟨σ, hf, rfl, _, _, _⟩ := state_repr h hr
  have hv' := hv
  rw [restrict_ver] at hv'
  by_cases hm : v ∈ (versions l ()).take d
  · rw [ite_eq_left hm] at hv'
    exact full_entry_bounds h hf hv'
  · simp [hm] at hv'

private theorem core_cur_bounds {d V S : ℕ} {l : List (Arrival Unit ℕ)}
    {p : State (ν := ℕ)} (h : Within d V S l)
    (hr : (checker d).run l = some p) {s r i : ℕ}
    (hc : p.core.cur s = some (r, i)) : s < S ∧ r < V ∧ i < V := by
  obtain ⟨σ, hf, rfl, hwf, _, _⟩ := state_repr h hr
  have hc' := hc
  rw [restrict_cur] at hc'
  by_cases hs : s ∈ sessionIds l
  · rw [ite_eq_left hs] at hc'
    obtain ⟨v, hv⟩ := hwf.cur_ver hc'
    have hb := full_entry_bounds h hf hv
    exact ⟨session_lt h hs, hb.2.1, hb.2.2⟩
  · simp [hs] at hc'

private theorem core_len_bound {d V S : ℕ} {l : List (Arrival Unit ℕ)}
    {p : State (ν := ℕ)} (h : Within d V S l)
    (hr : (checker d).run l = some p) (r : ℕ) : p.core.len r ≤ V := by
  obtain ⟨σ, _, rfl, hwf, _, hcount⟩ := state_repr h hr
  rw [restrict_len]
  split
  · exact (hwf.len_le r).trans hcount
  · exact Nat.zero_le _

private theorem full_cur_bounds {d V S : ℕ} {l : List (Arrival Unit ℕ)}
    {σ : Core ℕ} (h : Within d V S l)
    (hr : (OneKey.checker ℕ).run l = some σ) {s r i : ℕ}
    (hc : σ.cur s = some (r, i)) : r < V ∧ i < V := by
  obtain ⟨v, hv⟩ := (OneKey.wf_run h.1.1.noLateWriter hr).cur_ver hc
  exact (full_entry_bounds h hr hv).2

private theorem rootAt_mem_interface {d S : ℕ} {W L : List ℕ} {σ : Core ℕ} {r : ℕ}
    (hW : W.length ≤ d) (hL : L.length ≤ S)
    (hr : r ∈ interfaceRoots σ W L) :
    ∃ i : Fin (d + S),
      rootAt d S ⟨L, W, restrict W L σ⟩ i = some r := by
  unfold interfaceRoots at hr
  rw [List.mem_dedup] at hr
  rcases List.mem_append.mp hr with hr | hr
  · unfold windowRoots at hr
    rw [List.mem_dedup] at hr
    obtain ⟨x, hx, hxr⟩ := List.mem_map.mp hr
    obtain ⟨v, hv, hvx⟩ := List.mem_filterMap.mp hx
    rcases x with ⟨r', j⟩
    have er : r' = r := hxr
    subst r'
    let i : Fin (d + S) := ⟨W.idxOf v, by
      have hi := List.idxOf_lt_length_iff.mpr hv
      omega⟩
    refine ⟨i, ?_⟩
    have hvi : W[i.val]? = some v := List.getElem?_idxOf hv
    have hi : i.val < d := by
      have hi' := List.idxOf_lt_length_iff.mpr hv
      exact hi'.trans_le hW
    simp [rootAt, i, hi, hvi, restrict_ver, hv, hvx]
  · unfold currentEntries at hr
    obtain ⟨x, hx, hxr⟩ := List.mem_map.mp hr
    obtain ⟨s, hs, hsx⟩ := List.mem_filterMap.mp hx
    rcases x with ⟨r', j⟩
    have er : r' = r := hxr
    subst r'
    let i : Fin (d + S) := ⟨d + L.idxOf s, by
      have hi := List.idxOf_lt_length_iff.mpr hs
      omega⟩
    refine ⟨i, ?_⟩
    have hsi : L[i.val - d]? = some s := by
      simpa [i] using (List.getElem?_idxOf hs)
    have hi : ¬i.val < d := by simp [i]
    simp [rootAt, i, hi, restrict_cur, hs, hsx]

private theorem rootAt_interface {d S : ℕ} {W L : List ℕ} {σ : Core ℕ} {r : ℕ}
    (i : Fin (d + S))
    (hi : rootAt d S ⟨L, W, restrict W L σ⟩ i = some r) :
    r ∈ interfaceRoots σ W L := by
  by_cases hd : i.val < d
  · have hv : ∃ v, W[i.val]? = some v ∧
        ((restrict W L σ).ver v).map Prod.fst = some r := by
      simp [rootAt, hd] at hi
      exact Option.bind_eq_some_iff.mp hi
    obtain ⟨v, hv, hver⟩ := hv
    have hmem : v ∈ W := List.mem_of_getElem? hv
    have hfull : ∃ x, σ.ver v = some x ∧ x.1 = r := by
      rw [restrict_ver W L σ v, ite_eq_left hmem] at hver
      exact Option.map_eq_some_iff.mp hver
    unfold interfaceRoots
    rw [List.mem_dedup]
    apply List.mem_append_left
    unfold windowRoots
    rw [List.mem_dedup]
    apply List.mem_map.mpr
    obtain ⟨x, hfull, hxr⟩ := hfull
    exact ⟨x, List.mem_filterMap.mpr ⟨v, hmem, hfull⟩, hxr⟩
  · have hs : ∃ s, L[i.val - d]? = some s ∧
        ((restrict W L σ).cur s).map Prod.fst = some r := by
      simp [rootAt, hd] at hi
      exact Option.bind_eq_some_iff.mp hi
    obtain ⟨s, hs, hcur⟩ := hs
    have hmem : s ∈ L := List.mem_of_getElem? hs
    have hfull : ∃ x, σ.cur s = some x ∧ x.1 = r := by
      rw [restrict_cur W L σ s, ite_eq_left hmem] at hcur
      exact Option.map_eq_some_iff.mp hcur
    unfold interfaceRoots
    rw [List.mem_dedup]
    apply List.mem_append_right
    unfold currentEntries
    apply List.mem_map.mpr
    obtain ⟨x, hfull, hxr⟩ := hfull
    exact ⟨x, List.mem_filterMap.mpr ⟨s, hmem, hfull⟩, hxr⟩

private theorem stateCode_inj_restrict {d V S : ℕ} {W W' : List ℕ} {L L' : List ℕ}
    {σ τ : Core ℕ}
    (hW : W.length ≤ d) (hW' : W'.length ≤ d)
    (hWv : ∀ v ∈ W, v < V) (hWv' : ∀ v ∈ W', v < V)
    (hLv : L.length ≤ S) (hL'v : L'.length ≤ S)
    (hLs : ∀ s ∈ L, s < S) (hL's : ∀ s ∈ L', s < S)
    (hσv : ∀ v r i, σ.ver v = some (r, i) → v < V ∧ r < V ∧ i < V)
    (hτv : ∀ v r i, τ.ver v = some (r, i) → v < V ∧ r < V ∧ i < V)
    (hσc : ∀ s r i, σ.cur s = some (r, i) → r < V ∧ i < V)
    (hτc : ∀ s r i, τ.cur s = some (r, i) → r < V ∧ i < V)
    (hσl : ∀ r, σ.len r ≤ V) (hτl : ∀ r, τ.len r ≤ V)
    (hcode : stateCode d V S ⟨L, W, restrict W L σ⟩ =
      stateCode d V S ⟨L', W', restrict W' L' τ⟩) :
    (⟨L, W, restrict W L σ⟩ : State (ν := ℕ)) =
      ⟨L', W', restrict W' L' τ⟩ := by
  rcases Prod.mk.inj hcode with ⟨h₁, hrest⟩
  rcases Prod.mk.inj hrest with ⟨h₂, hrest⟩
  rcases Prod.mk.inj hrest with ⟨h₃, hrest⟩
  rcases Prod.mk.inj hrest with ⟨h₄, hrest⟩
  rcases Prod.mk.inj hrest with ⟨h₅, h₆⟩
  have hWeq : W = W' := listCode_inj hW hW' hWv hWv' h₁
  have hLeq : L = L' := listCode_inj hLv hL'v hLs hL's h₂
  subst W'
  subst L'
  apply congrArg (fun c : Core ℕ => (⟨L, W, c⟩ : State (ν := ℕ)))
  have hver : (restrict W L σ).ver = (restrict W L τ).ver := by
    funext v
    by_cases hv : v ∈ W
    · let i := W.idxOf v
      have hi : i < W.length := List.idxOf_lt_length_iff.mpr hv
      have hvi : W[i]? = some v := List.getElem?_idxOf hv
      have hc := congrFun h₃ ⟨i, hi.trans_le hW⟩
      simp only [hvi, Option.bind_some] at hc
      apply pairCode_option_inj
      · intro z hz
        rw [restrict_ver W L σ v, ite_eq_left hv] at hz
        exact (hσv v z.1 z.2 hz).2
      · intro z hz
        rw [restrict_ver W L τ v, ite_eq_left hv] at hz
        exact (hτv v z.1 z.2 hz).2
      · exact hc
    · rw [restrict_ver W L σ v, restrict_ver W L τ v,
        ite_eq_right hv, ite_eq_right hv]
  have hcur : (restrict W L σ).cur = (restrict W L τ).cur := by
    funext s
    by_cases hs : s ∈ L
    · let i := L.idxOf s
      have hi : i < L.length := List.idxOf_lt_length_iff.mpr hs
      have hsi : L[i]? = some s := List.getElem?_idxOf hs
      have hc := congrFun h₄ ⟨i, hi.trans_le hLv⟩
      simp only [hsi, Option.bind_some] at hc
      apply pairCode_option_inj
      · intro z hz
        have hz' : σ.cur s = some z := by
          simpa [restrict_cur, hs] using hz
        exact hσc s z.1 z.2 hz'
      · intro z hz
        have hz' : τ.cur s = some z := by
          simpa [restrict_cur, hs] using hz
        exact hτc s z.1 z.2 hz'
      · exact hc
    · simp [restrict_cur, hs]
  have hfullver : ∀ v, v ∈ W → σ.ver v = τ.ver v := by
    intro v hv
    have h := congrFun hver v
    rw [restrict_ver W L σ v, restrict_ver W L τ v,
      ite_eq_left hv, ite_eq_left hv] at h
    exact h
  have hfullcur : ∀ s, s ∈ L → σ.cur s = τ.cur s := by
    intro s hs
    have h := congrFun hcur s
    rw [restrict_cur W L σ s, restrict_cur W L τ s,
      ite_eq_left hs, ite_eq_left hs] at h
    exact h
  have hwindowRoot : ∀ r, r ∈ windowRoots σ W ↔ r ∈ windowRoots τ W := by
    intro r
    constructor
    · intro hr
      unfold windowRoots at hr ⊢
      rw [List.mem_dedup] at hr ⊢
      obtain ⟨x, hx, hxr⟩ := List.mem_map.mp hr
      obtain ⟨v, hv, hvx⟩ := List.mem_filterMap.mp hx
      have hvx' : τ.ver v = some x := by rw [← hfullver v hv, hvx]
      exact List.mem_map.mpr ⟨x, List.mem_filterMap.mpr ⟨v, hv, hvx'⟩, hxr⟩
    · intro hr
      unfold windowRoots at hr ⊢
      rw [List.mem_dedup] at hr ⊢
      obtain ⟨x, hx, hxr⟩ := List.mem_map.mp hr
      obtain ⟨v, hv, hvx⟩ := List.mem_filterMap.mp hx
      have hvx' : σ.ver v = some x := by rw [hfullver v hv, hvx]
      exact List.mem_map.mpr ⟨x, List.mem_filterMap.mpr ⟨v, hv, hvx'⟩, hxr⟩
  have hcurrentRoot : ∀ r,
      r ∈ (currentEntries σ L).map Prod.fst ↔ r ∈ (currentEntries τ L).map Prod.fst := by
    intro r
    constructor
    · intro hr
      unfold currentEntries at hr ⊢
      obtain ⟨x, hx, hxr⟩ := List.mem_map.mp hr
      obtain ⟨s, hs, hsx⟩ := List.mem_filterMap.mp hx
      have hsx' : τ.cur s = some x := by rw [← hfullcur s hs, hsx]
      exact List.mem_map.mpr ⟨x, List.mem_filterMap.mpr ⟨s, hs, hsx'⟩, hxr⟩
    · intro hr
      unfold currentEntries at hr ⊢
      obtain ⟨x, hx, hxr⟩ := List.mem_map.mp hr
      obtain ⟨s, hs, hsx⟩ := List.mem_filterMap.mp hx
      have hsx' : σ.cur s = some x := by rw [hfullcur s hs, hsx]
      exact List.mem_map.mpr ⟨x, List.mem_filterMap.mpr ⟨s, hs, hsx'⟩, hxr⟩
  have hinterface : ∀ r, r ∈ interfaceRoots σ W L ↔ r ∈ interfaceRoots τ W L := by
    intro r
    simp [interfaceRoots, hwindowRoot r, hcurrentRoot r]
  have hrootAt : ∀ i,
      rootAt d S ⟨L, W, restrict W L σ⟩ i =
        rootAt d S ⟨L, W, restrict W L τ⟩ i := by
    intro i
    by_cases hi : i.val < d
    · simp [rootAt, hi, hver]
    · simp [rootAt, hi, hcur]
  apply Core.ext hver
  · funext r
    by_cases hr : r ∈ windowRoots σ W
    · have hrt : r ∈ windowRoots τ W := (hwindowRoot r).mp hr
      have hr' := hr
      unfold windowRoots at hr'
      rw [List.mem_dedup] at hr'
      obtain ⟨x, hx, hxr⟩ := List.mem_map.mp hr'
      obtain ⟨v, hv, hvx⟩ := List.mem_filterMap.mp hx
      rcases x with ⟨r', j⟩
      have hxr' : r' = r := hxr
      subst r'
      let i : Fin (d + S) := ⟨W.idxOf v, by
        have hi := List.idxOf_lt_length_iff.mpr hv
        omega⟩
      have hvi : W[i.val]? = some v := List.getElem?_idxOf hv
      have hi : i.val < d := by
        have hi' := List.idxOf_lt_length_iff.mpr hv
        exact hi'.trans_le hW
      have hir : rootAt d S ⟨L, W, restrict W L σ⟩ i = some r := by
        simp [rootAt, i, hi, hvi, restrict_ver, hv, hvx]
      have hirt : rootAt d S ⟨L, W, restrict W L τ⟩ i = some r := by
        rw [← hrootAt i]
        exact hir
      have hc := congrFun h₅ i
      simp [hir, hirt] at hc
      apply lenCode_inj (V := V)
      · simpa [restrict_len, hr] using hσl r
      · simpa [restrict_len, hrt] using hτl r
      · exact hc
    · have hrt : r ∉ windowRoots τ W := by
        intro h
        exact hr ((hwindowRoot r).mpr h)
      rw [restrict_len, ite_eq_right hr, restrict_len, ite_eq_right hrt]
  · funext p q
    by_cases hp : p ∈ interfaceRoots σ W L
    · by_cases hq : q ∈ interfaceRoots σ W L
      · have hpt : p ∈ interfaceRoots τ W L := (hinterface p).mp hp
        have hqt : q ∈ interfaceRoots τ W L := (hinterface q).mp hq
        obtain ⟨i, hi⟩ := rootAt_mem_interface hW hLv hp
        obtain ⟨j, hj⟩ := rootAt_mem_interface hW hLv hq
        have hit : rootAt d S ⟨L, W, restrict W L τ⟩ i = some p := by
          rw [← hrootAt i]
          exact hi
        have hjt : rootAt d S ⟨L, W, restrict W L τ⟩ j = some q := by
          rw [← hrootAt j]
          exact hj
        have hc := congrFun (congrFun h₆ i) j
        simp [hi, hj, hit, hjt] at hc
        simpa [restrict_before, hp, hq, hpt, hqt] using hc
      · have hqt : q ∉ interfaceRoots τ W L := by
          intro h
          exact hq ((hinterface q).mpr h)
        have hpt : p ∈ interfaceRoots τ W L := (hinterface p).mp hp
        simp [restrict_before, hp, hq, hpt, hqt]
    · have hpt : p ∉ interfaceRoots τ W L := by
        intro h
        exact hp ((hinterface p).mpr h)
      simp [restrict_before, hp, hpt]
  · exact hcur

private theorem reached_stateCode_inj {d V S : ℕ} {l l' : List (Arrival Unit ℕ)}
    {p p' : State (ν := ℕ)} (hl : Within d V S l) (hl' : Within d V S l')
    (hr : (checker d).run l = some p) (hr' : (checker d).run l' = some p')
    (hc : stateCode d V S p = stateCode d V S p') : p = p' := by
  obtain ⟨σ, hσ, hp, hwfσ, _, hcountσ⟩ := state_repr hl hr
  obtain ⟨τ, hτ, hp', hwfτ, _, hcountτ⟩ := state_repr hl' hr'
  have hw := window_values hl hr
  have hw' := window_values hl' hr'
  have hs := session_values hl hr
  have hs' := session_values hl' hr'
  rw [hp] at hw hs
  rw [hp'] at hw' hs'
  rw [hp, hp'] at hc ⊢
  apply stateCode_inj_restrict (σ := σ) (τ := τ)
    (W := (versions l ()).take d) (W' := (versions l' ()).take d)
    (L := sessionIds l) (L' := sessionIds l') (hW := hw.1) (hW' := hw'.1)
    (hWv := hw.2) (hWv' := hw'.2) (hLv := hs.1) (hL'v := hs'.1)
    (hLs := hs.2) (hL's := hs'.2)
  · intro v r i hv
    exact full_entry_bounds hl hσ hv
  · intro v r i hv
    exact full_entry_bounds hl' hτ hv
  · intro s r i hv
    exact (full_cur_bounds hl hσ hv)
  · intro s r i hv
    exact (full_cur_bounds hl' hτ hv)
  · intro r
    exact (hwfσ.len_le r).trans hcountσ
  · intro r
    exact (hwfτ.len_le r).trans hcountτ
  · exact hc

private theorem describe_inj {d V S : ℕ} {l l' : List (Arrival Unit ℕ)}
    (hl : Within d V S l) (hl' : Within d V S l')
    {p p' : (checker d).State}
    (hr : (checker d).run l = p) (hr' : (checker d).run l' = p')
    (hc : describe d V S p = describe d V S p') : p = p' := by
  cases p with
  | none =>
    cases p' with
    | none => rfl
    | some p' => simp [describe] at hc
  | some p =>
    cases p' with
    | none => simp [describe] at hc
    | some p' =>
      simp only [describe, Option.some.injEq] at hc
      have he := reached_stateCode_inj hl hl' hr hr' hc
      exact congrArg some he

/-- On `Within d V S`, a code with `bits d V S` bits separates the states of `checker d`. -/
theorem usesBits (d V S : ℕ) :
    (checker d).UsesBits (Within d V S) (bits d V S) := by
  have hc := code_card d V S
  rw [← Fintype.card_fin (2 ^ bits d V S)] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun s => e (describe d V S s), ?_⟩
  intro l l' hl hl' he
  have hdesc : describe d V S ((checker d).run l) =
      describe d V S ((checker d).run l') := by
    apply e.injective
    exact he
  exact describe_inj hl hl' rfl rfl hdesc

/-- The fixed-limit form of the bit bound. -/
theorem bits_le (d V S : ℕ) :
    bits d V S ≤
      (4 * d + 3 * S) * Nat.clog 2 (V + 1) +
        (S * Nat.clog 2 (S + 1) + (d + S) ^ 2 + 1) := by
  unfold bits
  omega

end IsolationMonitoring.Optimal.SI.ChainWindow
