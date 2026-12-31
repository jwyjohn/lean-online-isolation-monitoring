module

public import IsolationMonitoring.Monitoring.Optimal.SI.ChainWindow
public import IsolationMonitoring.Monitoring.Optimal.SI.ChainCorrect

/-!
# Correctness of the chain checker with a version window

This file proves the query equations for a restricted chain state.

## Main statements

* `restrict_ver`, `restrict_cur`, `restrict_len` and `restrict_before` describe the tables.
* `step_isSome` compares one restricted step with one full step.
* `sessionIds` and `expectedState` describe the state reached by the full checker.
* `run_eq_restrict` proves the state equation on stale inputs.
* `monitors` proves correctness on stale inputs for levels at least SI.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SI.ChainWindow

open History Staleness
open Optimal.SI.OneKey

variable {ν : Type} [DecidableEq ν]

private theorem foldVersions_lookup (xs : List ν) (m : Finmap (fun _ : ν => ν × ℕ))
    (σ : Core ν) (v : ν) :
    (xs.foldl (fun m v => (σ.ver v).elim m fun x => m.insert v x) m).lookup v =
      if v ∈ xs then (σ.ver v).elim (m.lookup v) some else m.lookup v := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl, List.mem_cons]
    by_cases h : v = x
    · subst v
      cases hv : σ.ver x with
      | none =>
        rw [ih]
        by_cases hxs : x ∈ xs <;> simp [hv, hxs]
      | some y =>
        rw [ih]
        by_cases hxs : x ∈ xs <;> simp [hv, hxs]
    · cases hv : σ.ver x with
      | none =>
        rw [ih]
        by_cases hxs : v ∈ xs <;> simp [h, hxs]
      | some y =>
        rw [ih]
        by_cases hxs : v ∈ xs <;> simp [h, hxs]

private theorem foldEnds_lookup (xs : List ν) (m : Finmap (fun _ : ν => ℕ)) (σ : Core ν)
    (r : ν) :
    (xs.foldl (fun m r => (σ.ends.lookup r).elim m fun i => m.insert r i) m).lookup r =
      if r ∈ xs then (σ.ends.lookup r).elim (m.lookup r) some else m.lookup r := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl, List.mem_cons]
    by_cases h : r = x
    · subst r
      cases hv : σ.ends.lookup x with
      | none =>
        rw [ih]
        by_cases hxs : x ∈ xs <;> simp [hv, hxs]
      | some y =>
        rw [ih]
        by_cases hxs : x ∈ xs <;> simp [hv, hxs]
    · cases hv : σ.ends.lookup x with
      | none =>
        rw [ih]
        by_cases hxs : r ∈ xs <;> simp [h, hxs]
      | some y =>
        rw [ih]
        by_cases hxs : r ∈ xs <;> simp [h, hxs]

omit [DecidableEq ν] in
private theorem foldSessions_lookup (xs : List ℕ) (m : Finmap (fun _ : ℕ => ν × ℕ))
    (σ : Core ν) (s : ℕ) :
    (xs.foldl (fun m s => (σ.cur s).elim m fun x => m.insert s x) m).lookup s =
      if s ∈ xs then (σ.cur s).elim (m.lookup s) some else m.lookup s := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl, List.mem_cons]
    by_cases h : s = x
    · subst s
      cases hv : σ.cur x with
      | none =>
        rw [ih]
        by_cases hxs : x ∈ xs <;> simp [hv, hxs]
      | some y =>
        rw [ih]
        by_cases hxs : x ∈ xs <;> simp [hv, hxs]
    · cases hv : σ.cur x with
      | none =>
        rw [ih]
        by_cases hxs : s ∈ xs <;> simp [h, hxs]
      | some y =>
        rw [ih]
        by_cases hxs : s ∈ xs <;> simp [h, hxs]

private theorem tableVersions_lookup (W : List ν) (σ : Core ν) (v : ν) :
    (tableVersions W σ).lookup v = if v ∈ W then σ.ver v else none := by
  by_cases hv : v ∈ W
  · cases he : σ.ver v <;>
      simp [tableVersions, foldVersions_lookup, hv, he]
  · simp [tableVersions, foldVersions_lookup, hv]

private theorem tableEnds_lookup (rs : List ν) (σ : Core ν) (r : ν) :
    (tableEnds rs σ).lookup r = if r ∈ rs then σ.ends.lookup r else none := by
  by_cases hr : r ∈ rs
  · cases he : σ.ends.lookup r <;>
      simp [tableEnds, foldEnds_lookup, hr, he]
  · simp [tableEnds, foldEnds_lookup, hr]

omit [DecidableEq ν] in
private theorem tableSessions_lookup (S : List ℕ) (σ : Core ν) (s : ℕ) :
    (tableSessions S σ).lookup s = if s ∈ S then σ.cur s else none := by
  by_cases hs : s ∈ S
  · cases he : σ.cur s <;>
      simp [tableSessions, foldSessions_lookup, hs, he]
  · simp [tableSessions, foldSessions_lookup, hs]

/-- The restricted state keeps the version entries in the window. -/
theorem restrict_ver (W : List ν) (S : List ℕ) (σ : Core ν) (v : ν) :
    (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).ver v =
      if v ∈ W then σ.ver v else none := by
  simp [IsolationMonitoring.Optimal.SI.ChainWindow.restrict, restrict, Core.ver,
    tableVersions_lookup]

/-- The restricted state keeps the current entries of the selected sessions. -/
theorem restrict_cur (W : List ν) (S : List ℕ) (σ : Core ν) (s : ℕ) :
    (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).cur s =
      if s ∈ S then σ.cur s else none := by
  simp [IsolationMonitoring.Optimal.SI.ChainWindow.restrict, restrict, Core.cur,
    tableSessions_lookup]

/-- The restricted state keeps the length of each chain root in the window. -/
theorem restrict_len (W : List ν) (S : List ℕ) (σ : Core ν) (r : ν) :
    (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).len r =
      if r ∈ windowRoots σ W then σ.len r else 0 := by
  by_cases hr : r ∈ windowRoots σ W
  · cases he : σ.ends.lookup r <;>
      simp [IsolationMonitoring.Optimal.SI.ChainWindow.restrict, restrict, Core.len,
        tableEnds_lookup, hr]
  · cases he : σ.ends.lookup r <;>
      simp [IsolationMonitoring.Optimal.SI.ChainWindow.restrict, restrict, Core.len,
        tableEnds_lookup, hr]

/-- The restricted order is the full order on interface roots. -/
theorem restrict_before (W : List ν) (S : List ℕ) (σ : Core ν) (p q : ν) :
    (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).before p q =
      if p ∈ interfaceRoots σ W S ∧ q ∈ interfaceRoots σ W S then
        σ.before p q else false := by
  by_cases hp : p ∈ interfaceRoots σ W S <;>
    by_cases hq : q ∈ interfaceRoots σ W S <;>
      simp [IsolationMonitoring.Optimal.SI.ChainWindow.restrict, restrict, Core.before, hp,
        hq]

private theorem restrict_lt (W : List ν) (S : List ℕ) (σ : Core ν) (x y : ν × ℕ)
    (hx : x.1 ∈ interfaceRoots σ W S) (hy : y.1 ∈ interfaceRoots σ W S) :
    (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).lt x y = σ.lt x y := by
  by_cases h : x.1 = y.1
  · simp [OneKey.Core.lt, h]
  · simp [OneKey.Core.lt, h, restrict_before W S σ x.1 y.1, hx, hy]

private theorem filterMap_congr {α β : Type} (f g : α → Option β) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap]
    rw [h x (by simp)]
    rw [ih]
    intro y hy
    exact h y (by simp [hy])

/-- A restricted state resolves each read whose value is in the window. -/
theorem restrict_readEntries (W : List ν) (S : List ℕ) (σ : Core ν)
    (a : Arrival Unit ν) (ha : ∀ kv ∈ a.txn.extReads, kv.2 ∈ W) :
    (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).readEntries a =
      σ.readEntries a := by
  unfold OneKey.Core.readEntries
  apply filterMap_congr
  intro kv hkv
  have hv : kv.2 ∈ W := ha kv hkv
  rw [restrict_ver W S σ kv.2]
  simp [hv]

private theorem versions_take_nodup {d : ℕ} {l : List (Arrival Unit ν)}
    (hl : Admissible.stale d l) :
    ((versions l ()).take d).Nodup :=
  List.Pairwise.take (versions_nodup hl.differentiated ())

omit [DecidableEq ν] in
private theorem nextWindow_versions (d : ℕ) (l : List (Arrival Unit ν))
    (a : Arrival Unit ν) :
    nextWindow d (versions l () |>.take d) a = (versions (l ++ [a]) ()).take d := by
  cases d with
  | zero => simp [nextWindow, versions_concat]
  | succ d =>
    cases hw : a.txn.lastWrite () <;>
      simp [nextWindow, versions_concat, hw]
    rw [List.take_take, Nat.min_eq_left (Nat.le_succ d)]

omit [DecidableEq ν] in
private theorem mem_nextWindow_of_ne (d : ℕ) (W : List ν) (a : Arrival Unit ν)
    {v c : ν} (hw : a.txn.lastWrite () = some c)
    (hv : v ∈ nextWindow d W a) (hne : v ≠ c) : v ∈ W := by
  have hv' := List.mem_of_mem_take hv
  simp [hw, hne] at hv'
  exact hv'

 /-- The session identifiers that occur in an input, in reverse first-seen order. -/
def sessionIds (l : List (Arrival Unit ν)) : List ℕ :=
  (l.reverse.map Arrival.sid).dedup

omit [DecidableEq ν] in
private theorem sessionIds_concat (l : List (Arrival Unit ν)) (a : Arrival Unit ν) :
    sessionIds (l ++ [a]) =
      if a.sid ∈ sessionIds l then sessionIds l else a.sid :: sessionIds l := by
  have hm : a.sid ∈ (List.map Arrival.sid l).reverse ↔ ∃ b ∈ l, b.sid = a.sid := by
    simp [List.mem_reverse]
  by_cases h : a.sid ∈ (List.map Arrival.sid l).reverse
  · simp [sessionIds, List.reverse_append, h]
  · simp [sessionIds, List.reverse_append, h]

omit [DecidableEq ν] in
private theorem mem_sessionIds (l : List (Arrival Unit ν)) (s : ℕ) :
    s ∈ sessionIds l ↔ s ∈ l.map Arrival.sid := by
  simp [sessionIds]

private theorem windowRoot_of_ver (W : List ν) (σ : Core ν) {v : ν} {x : ν × ℕ}
    (hv : v ∈ W) (he : σ.ver v = some x) : x.1 ∈ windowRoots σ W := by
  apply List.mem_dedup.mpr
  apply List.mem_map.mpr
  refine ⟨x, ?_, rfl⟩
  exact List.mem_filterMap.mpr ⟨v, hv, he⟩

private theorem currentRoot_interface (W : List ν) (S : List ℕ) (σ : Core ν) {s : ℕ}
    {x : ν × ℕ} (hs : s ∈ S) (he : σ.cur s = some x) :
    x.1 ∈ interfaceRoots σ W S := by
  apply List.mem_dedup.mpr
  apply List.mem_append.mpr
  exact Or.inr (List.mem_map.mpr ⟨x, List.mem_filterMap.mpr ⟨s, hs, he⟩, rfl⟩)

private theorem readRoot_interface (W : List ν) (S : List ℕ) (σ : Core ν)
    {a : Arrival Unit ν} {y : ν × ℕ}
    (ha : ∀ kv ∈ a.txn.extReads, kv.2 ∈ W) (hy : y ∈ σ.readEntries a) :
    y.1 ∈ interfaceRoots σ W S := by
  obtain ⟨v, hv, he⟩ := OneKey.Core.mem_readEntries.mp hy
  apply List.mem_dedup.mpr
  apply List.mem_append.mpr
  exact Or.inl (windowRoot_of_ver W σ (ha ((), v) hv) he)

private theorem restrict_cur_eq (W : List ν) (S : List ℕ) (σ : Core ν) {s : ℕ}
    (hs : s ∈ S) :
    (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).cur s = σ.cur s := by
  simp [restrict_cur W S σ s, hs]

private theorem restrict_blocked (W : List ν) (S : List ℕ) (σ : Core ν) {s : ℕ}
    (hcur : ∀ _hs : s ∉ S, σ.cur s = none) {a : Arrival Unit ν} {y : ν × ℕ}
    (ha : ∀ kv ∈ a.txn.extReads, kv.2 ∈ W) (hy : y ∈ σ.readEntries a) :
    (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).blocked s y =
      σ.blocked s y := by
  have hce : (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).cur s =
      σ.cur s := by
    by_cases hs : s ∈ S
    · exact restrict_cur_eq W S σ hs
    · simp [restrict_cur W S σ s, hs, hcur hs]
  cases hc : σ.cur s with
  | none => simp [OneKey.Core.blocked, hce, hc]
  | some x =>
    have hs : s ∈ S := by
      by_contra hs
      rw [hcur hs] at hc
      cases hc
    have hx : x.1 ∈ interfaceRoots σ W S := currentRoot_interface W S σ hs hc
    have hy' : y.1 ∈ interfaceRoots σ W S := readRoot_interface W S σ ha hy
    simp [OneKey.Core.blocked, hce, hc, restrict_lt W S σ y x hy' hx]

private theorem restrict_before_support (W : List ν) (S : List ℕ) (σ : Core ν)
    {p q : ν} (h :
      (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).before p q = true) :
    p ∈ interfaceRoots σ W S ∧ q ∈ interfaceRoots σ W S := by
  rw [restrict_before W S σ p q] at h
  by_cases hp : p ∈ interfaceRoots σ W S <;>
    by_cases hq : q ∈ interfaceRoots σ W S <;> simp [hp, hq] at h ⊢

private theorem restrict_before_iff (W : List ν) (S : List ℕ) (σ : Core ν) (p q : ν) :
    (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).before p q = true ↔
      p ∈ interfaceRoots σ W S ∧ q ∈ interfaceRoots σ W S ∧ σ.before p q = true := by
  rw [restrict_before W S σ p q]
  by_cases hp : p ∈ interfaceRoots σ W S <;>
    by_cases hq : q ∈ interfaceRoots σ W S <;> simp [hp, hq]

private theorem restrict_join_support (W : List ν) (S : List ℕ) (σ : Core ν)
    {s : ℕ} {r p q : ν}
    (hr : r ∈ interfaceRoots σ W S)
    (hc : ∀ x, (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).cur s =
      some x → x.1 ∈ interfaceRoots σ W S)
    (h : (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).join s r p q = true) :
    p ∈ interfaceRoots σ W S ∧ q ∈ interfaceRoots σ W S := by
  rcases OneKey.Core.join_iff.mp h with h | ⟨x, hx, hne, hp, hq⟩
  · exact restrict_before_support W S σ h
  · have hx' := hc x hx
    constructor
    · rcases hp with rfl | hp
      · exact hx'
      · exact (restrict_before_support W S σ hp).1
    · rcases hq with rfl | hq
      · exact hr
      · exact (restrict_before_support W S σ hq).2

private theorem restrict_join (W : List ν) (S : List ℕ) (σ : Core ν) {s : ℕ} {r p q : ν}
    (hr : r ∈ interfaceRoots σ W S) (hp : p ∈ interfaceRoots σ W S)
    (hq : q ∈ interfaceRoots σ W S)
    (hcur : (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).cur s =
      σ.cur s)
    (hcurRoot : ∀ x, σ.cur s = some x → x.1 ∈ interfaceRoots σ W S) :
    (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).join s r p q =
      σ.join s r p q := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rcases OneKey.Core.join_iff.mp h with h | ⟨x, hx, hne, hp', hq'⟩
    · have hh := (restrict_before_iff W S σ p q).mp h
      exact OneKey.Core.join_iff.mpr (Or.inl hh.2.2)
    · have hx' : σ.cur s = some x := hcur ▸ hx
      apply OneKey.Core.join_iff.mpr
      refine Or.inr ⟨x, hx', hne, ?_, ?_⟩
      · rcases hp' with e | hp'
        · exact Or.inl e
        · have hh := (restrict_before_iff W S σ p x.1).mp hp'
          exact Or.inr hh.2.2
      · rcases hq' with e | hq'
        · exact Or.inl e
        · have hh := (restrict_before_iff W S σ r q).mp hq'
          exact Or.inr hh.2.2
  · intro h
    rcases OneKey.Core.join_iff.mp h with h | ⟨x, hx, hne, hp', hq'⟩
    · have hh := (restrict_before_iff W S σ p q).mpr ⟨hp, hq, h⟩
      exact OneKey.Core.join_iff.mpr (Or.inl hh)
    · have hx' : (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).cur s =
          some x := hcur ▸ hx
      apply OneKey.Core.join_iff.mpr
      refine Or.inr ⟨x, hx', hne, ?_, ?_⟩
      have hxroot := hcurRoot x hx
      · rcases hp' with e | hp'
        · exact Or.inl e
        · exact Or.inr ((restrict_before_iff W S σ p x.1).mpr ⟨hp, hxroot, hp'⟩)
      · rcases hq' with e | hq'
        · exact Or.inl e
        · exact Or.inr ((restrict_before_iff W S σ r q).mpr ⟨hr, hq, hq'⟩)

private theorem mem_windowRoots (W : List ν) (σ : Core ν) {r : ν}
    (hr : r ∈ windowRoots σ W) :
    ∃ v ∈ W, ∃ i, σ.ver v = some (r, i) := by
  rw [windowRoots] at hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  obtain ⟨v, hv, he⟩ := List.mem_filterMap.mp hx
  refine ⟨v, hv, x.2, ?_⟩
  exact he

private theorem restrict_congr (W : List ν) (S : List ℕ) (σ τ : Core ν)
    (hver : ∀ v, v ∈ W → σ.ver v = τ.ver v)
    (hcur : ∀ s, s ∈ S → σ.cur s = τ.cur s)
    (hlen : ∀ r, r ∈ windowRoots σ W → σ.ends.lookup r = τ.ends.lookup r)
    (hbefore : ∀ p q, p ∈ interfaceRoots σ W S → q ∈ interfaceRoots σ W S →
      σ.before p q = τ.before p q) :
    IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ =
      IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S τ := by
  have hwr : windowRoots σ W = windowRoots τ W := by
    unfold windowRoots
    have hfilter : W.filterMap σ.ver = W.filterMap τ.ver :=
      filterMap_congr σ.ver τ.ver W hver
    rw [hfilter]
  have hse : currentEntries σ S = currentEntries τ S := by
    unfold currentEntries
    have hfilter : S.filterMap σ.cur = S.filterMap τ.cur :=
      filterMap_congr σ.cur τ.cur S hcur
    rw [hfilter]
  have hir : interfaceRoots σ W S = interfaceRoots τ W S := by
    simp [interfaceRoots, hwr, hse]
  apply OneKey.Core.ext
  · funext v
    by_cases hv : v ∈ W
    · simp [restrict_ver W S σ v, restrict_ver W S τ v, hv, hver v hv]
    · simp [restrict_ver W S σ v, restrict_ver W S τ v, hv]
  · funext r
    by_cases hr : r ∈ windowRoots σ W
    · have he := hlen r hr
      have hlen' : σ.len r = τ.len r := by
        unfold OneKey.Core.len
        rw [he]
      have hr' : r ∈ windowRoots τ W := by simpa [hwr] using hr
      simp [restrict_len W S σ r, restrict_len W S τ r, hr, hr', hlen']
    · have hr' : r ∉ windowRoots τ W := by simpa [hwr] using hr
      simp [restrict_len W S σ r, restrict_len W S τ r, hr, hr']
  · funext p q
    have hp' : p ∈ interfaceRoots τ W S ↔ p ∈ interfaceRoots σ W S := by rw [hir]
    have hq' : q ∈ interfaceRoots τ W S ↔ q ∈ interfaceRoots σ W S := by rw [hir]
    by_cases hp : p ∈ interfaceRoots σ W S <;>
      by_cases hq : q ∈ interfaceRoots σ W S
    · simp [restrict_before W S σ p q, restrict_before W S τ p q, hp, hq, hp', hq',
        hbefore p q hp hq]
    · simp [restrict_before W S σ p q, restrict_before W S τ p q, hp, hq, hp', hq']
    · simp [restrict_before W S σ p q, restrict_before W S τ p q, hp, hq, hp', hq']
    · simp [restrict_before W S σ p q, restrict_before W S τ p q, hp, hq, hp', hq']
  · funext s
    by_cases hs : s ∈ S
    · simp [restrict_cur W S σ s, restrict_cur W S τ s, hs, hcur s hs]
    · simp [restrict_cur W S σ s, restrict_cur W S τ s, hs]

private theorem not_interface_of_fresh (W : List ν) (S : List ℕ) (σ : Core ν)
    (hσ : σ.WF) {c : ν} (hc : σ.ver c = none) :
    c ∉ interfaceRoots σ W S := by
  intro h
  rw [interfaceRoots, List.mem_dedup] at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨v, hv, i, hvi⟩ := mem_windowRoots W σ h
    have hr := hσ.ver_root_some (r := c) (d := i) hvi
    rw [hc] at hr
    cases hr
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    obtain ⟨s, hs, hcur⟩ := List.mem_filterMap.mp hx
    obtain ⟨v, hv⟩ := hσ.cur_ver hcur
    have hr := hσ.ver_root_some (r := x.1) (d := x.2) hv
    rw [hc] at hr
    cases hr

private theorem restrict_before_fresh (W : List ν) (S : List ℕ) (σ : Core ν)
    (hσ : σ.WF) {c p : ν} (hc : σ.ver c = none) :
    (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).before c p = false := by
  have hnot := not_interface_of_fresh W S σ hσ hc
  rw [restrict_before]
  simp [hnot]

private theorem restrict_before_fresh' (W : List ν) (S : List ℕ) (σ : Core ν)
    (hσ : σ.WF) {c p : ν} (hc : σ.ver c = none) :
    (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).before p c = false := by
  have hnot := not_interface_of_fresh W S σ hσ hc
  rw [restrict_before]
  simp [hnot]

private theorem full_before_fresh (σ : Core ν) (hσ : σ.WF) {c p : ν}
    (hc : σ.ver c = none) : σ.before c p = false := by
  rw [← Bool.not_eq_true]
  intro h
  have hr := hσ.before_root h
  rw [hc] at hr
  cases hr.1

private theorem full_before_fresh' (σ : Core ν) (hσ : σ.WF) {c p : ν}
    (hc : σ.ver c = none) : σ.before p c = false := by
  rw [← Bool.not_eq_true]
  intro h
  have hr := hσ.before_root h
  rw [hc] at hr
  cases hr.2

private theorem restrict_join_newRoot (W : List ν) (S : List ℕ) (σ : Core ν)
    {s : ℕ} {c p q : ν} (hσ : σ.WF) (hc : σ.ver c = none)
    (hcur : (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).cur s =
      σ.cur s)
    (hcurRoot : ∀ x, σ.cur s = some x → x.1 ∈ interfaceRoots σ W S)
    (hp : p = c ∨ p ∈ interfaceRoots σ W S)
    (hq : q = c ∨ q ∈ interfaceRoots σ W S) :
    (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).join s c p q =
      σ.join s c p q := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hR
    rcases OneKey.Core.join_iff.mp hR with hB | ⟨x, hx, hne, hp', hq'⟩
    · apply OneKey.Core.join_iff.mpr
      apply Or.inl
      rcases hp with e | hp
      · subst p
        exact False.elim (Bool.noConfusion
          ((restrict_before_fresh W S σ hσ hc).symm.trans hB))
      · rcases hq with e | hq
        · subst q
          exact False.elim (Bool.noConfusion
            ((restrict_before_fresh' W S σ hσ hc).symm.trans hB))
        · exact (restrict_before_iff W S σ p q).mp hB |>.2.2
    · have hfull : σ.cur s = some x := hcur.symm.trans hx
      apply OneKey.Core.join_iff.mpr
      refine Or.inr ⟨x, hfull, hne, ?_, ?_⟩
      · rcases hp with e | hp
        · subst p
          rcases hp' with e' | hp'
          · exact False.elim (hne e'.symm)
          · exact False.elim (by
              rw [restrict_before_fresh W S σ hσ hc] at hp'
              exact Bool.noConfusion hp')
        · rcases hp' with e | hp'
          · exact Or.inl e
          · exact Or.inr ((restrict_before_iff W S σ p x.1).mp hp').2.2
      · rcases hq with e | hq
        · exact Or.inl e
        · rcases hq' with e | hq'
          · have hqc : c ∈ interfaceRoots σ W S := by simpa [e] using hq
            exact False.elim (not_interface_of_fresh W S σ hσ hc hqc)
          · exact False.elim (Bool.noConfusion
              ((restrict_before_fresh W S σ hσ hc).symm.trans hq'))
  · intro hσj
    rcases OneKey.Core.join_iff.mp hσj with hB | ⟨x, hx, hne, hp', hq'⟩
    · apply OneKey.Core.join_iff.mpr
      apply Or.inl
      rcases hp with e | hp
      · subst p
        exact False.elim (Bool.noConfusion
          ((full_before_fresh σ hσ hc).symm.trans hB))
      · rcases hq with e | hq
        · subst q
          exact False.elim (Bool.noConfusion
            ((full_before_fresh' σ hσ hc).symm.trans hB))
        · exact (restrict_before_iff W S σ p q).mpr ⟨hp, hq, hB⟩
    · have hR : (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).cur s =
          some x := hcur.trans hx
      apply OneKey.Core.join_iff.mpr
      refine Or.inr ⟨x, hR, hne, ?_, ?_⟩
      · rcases hp with e | hp
        · subst p
          rcases hp' with e' | hp'
          · exact False.elim (hne e'.symm)
          · exact False.elim (Bool.noConfusion
              ((full_before_fresh σ hσ hc).symm.trans hp'))
        · rcases hp' with e | hp'
          · exact Or.inl e
          · exact Or.inr ((restrict_before_iff W S σ p x.1).mpr
              ⟨hp, hcurRoot x hx, hp'⟩)
      · rcases hq with e | hq
        · exact Or.inl e
        · rcases hq' with e | hq'
          · have hqc : c ∈ interfaceRoots σ W S := by simpa [e] using hq
            exact False.elim (not_interface_of_fresh W S σ hσ hc hqc)
          · exact False.elim (Bool.noConfusion
              ((full_before_fresh σ hσ hc).symm.trans hq'))

private theorem restrict_newRoot (W : List ν) (S : List ℕ) (W' : List ν) (S' : List ℕ)
    (σ : Core ν) {s : ℕ} {c : ν} (hσ : σ.WF) (hc : σ.ver c = none)
    (hW' : ∀ v, v ∈ W' → v = c ∨ v ∈ W)
    (hS' : ∀ t, t ∈ S' → t = s ∨ t ∈ S)
    (hcur : ∀ t, (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).cur t =
      σ.cur t)
    (hcurRoot : ∀ x, σ.cur s = some x → x.1 ∈ interfaceRoots σ W S) :
    IsolationMonitoring.Optimal.SI.ChainWindow.restrict W' S'
        ((IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).newRoot s c) =
      IsolationMonitoring.Optimal.SI.ChainWindow.restrict W' S'
        (σ.newRoot s c) := by
  let R := IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ
  apply restrict_congr (W := W') (S := S') (R.newRoot s c) (σ.newRoot s c)
  · intro v hv
    by_cases ev : v = c
    · subst v
      simp [OneKey.Core.ver_newRoot]
    · have hvW : v ∈ W := (hW' v hv).resolve_left ev
      have hver : R.ver v = σ.ver v := by
        rw [restrict_ver W S σ v, ite_eq_left hvW]
      simp [OneKey.Core.ver_newRoot, hver, ev]
  · intro t ht
    by_cases et : t = s
    · subst t
      simp [OneKey.Core.cur_newRoot]
    · have htS : t ∈ S := (hS' t ht).resolve_left et
      have hct := hcur t
      change R.cur t = σ.cur t at hct
      simp [OneKey.Core.cur_newRoot, hct, et]
  · intro r hr
    obtain ⟨v, hv, i, hvi⟩ := mem_windowRoots W' (R.newRoot s c) hr
    by_cases ev : v = c
    · subst v
      simp only [OneKey.Core.ver_newRoot, Function.update_self] at hvi
      obtain ⟨er, ei⟩ := Prod.mk.inj (Option.some.inj hvi)
      subst r
      subst i
      simp [OneKey.Core.newRoot]
    · have hvW : v ∈ W := (hW' v hv).resolve_left ev
      have hver : R.ver v = σ.ver v := by
        rw [restrict_ver W S σ v, ite_eq_left hvW]
      rw [OneKey.Core.ver_newRoot, Function.update_of_ne ev] at hvi
      have hvσ : σ.ver v = some (r, i) := hver.symm.trans hvi
      have hrσ : r ∈ windowRoots σ W := windowRoot_of_ver W σ hvW hvσ
      have he : R.ends.lookup r = σ.ends.lookup r := by
        simp [R, IsolationMonitoring.Optimal.SI.ChainWindow.restrict, restrict,
          tableEnds_lookup, hrσ]
      have er : r ≠ c := by
        intro e
        subst r
        have hr' := hσ.ver_root_some (r := c) (d := i) hvσ
        rw [hc] at hr'
        cases hr'
      simp only [OneKey.Core.newRoot]
      rw [Finmap.lookup_insert_of_ne _ er, Finmap.lookup_insert_of_ne _ er, he]
  · intro p q hp hq
    have support : ∀ z, z ∈ interfaceRoots (R.newRoot s c) W' S' →
        z = c ∨ z ∈ interfaceRoots σ W S := by
      intro z hz
      rw [interfaceRoots] at hz
      rw [List.mem_dedup] at hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨v, hv, i, hvi⟩ := mem_windowRoots W' (R.newRoot s c) hz
        by_cases ev : v = c
        · subst v
          simp only [OneKey.Core.ver_newRoot, Function.update_self] at hvi
          obtain ⟨er, ei⟩ := Prod.mk.inj (Option.some.inj hvi)
          exact Or.inl er.symm
        · have hvW : v ∈ W := (hW' v hv).resolve_left ev
          have hver : R.ver v = σ.ver v := by
            rw [restrict_ver W S σ v, ite_eq_left hvW]
          rw [OneKey.Core.ver_newRoot, Function.update_of_ne ev] at hvi
          exact Or.inr (by
            apply List.mem_dedup.mpr
            apply List.mem_append.mpr
            exact Or.inl (windowRoot_of_ver W σ hvW (hver.symm.trans hvi)))
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        obtain ⟨t, ht, htx⟩ := List.mem_filterMap.mp hx
        by_cases et : t = s
        · subst t
          rw [OneKey.Core.cur_newRoot, Function.update_self] at htx
          obtain rfl := Option.some.inj htx
          exact Or.inl rfl
        · have htS : t ∈ S := (hS' t ht).resolve_left et
          rw [OneKey.Core.cur_newRoot, Function.update_of_ne et] at htx
          have hfull : σ.cur t = some x := (hcur t).symm.trans htx
          exact Or.inr (currentRoot_interface W S σ htS hfull)
    have hp' := support p hp
    have hq' := support q hq
    simp only [OneKey.Core.before_newRoot]
    exact restrict_join_newRoot W S σ hσ hc (hcur s) hcurRoot hp' hq'

private theorem restrict_moved (W : List ν) (S : List ℕ) (σ : Core ν) {s : ℕ} {y : ν × ℕ}
    (hy : y.1 ∈ interfaceRoots σ W S)
    (hcur : (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).cur s =
      σ.cur s)
    (hcurRoot : ∀ x, σ.cur s = some x → x.1 ∈ interfaceRoots σ W S)
    (S' : List ℕ) (hS' : ∀ t, t ∈ S' → t = s ∨ t ∈ S)
    (hs : s ∈ S' ) :
    IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S'
        ((IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).moved s y) =
      IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S'
        (σ.moved s y) := by
  let R := IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ
  let R' := R.moved s y
  let T := σ.moved s y
  apply restrict_congr (W := W) (S := S') R' T
  · intro v hv
    dsimp [R', T]
    simpa [hv] using (restrict_ver W S σ v)
  · intro t ht
    have htcase := hS' t ht
    rcases htcase with rfl | ht
    · simp [R', T, OneKey.Core.cur_moved]
    · have hcurt : R.cur t = σ.cur t := by
        exact restrict_cur_eq W S σ ht
      by_cases e : t = s
      · subst t
        simp [R', T, OneKey.Core.cur_moved]
      · simp [R', T, OneKey.Core.cur_moved, hcurt, e]
  · intro r hr
    obtain ⟨v, hv, i, hvi⟩ := mem_windowRoots W R hr
    have hvσ : σ.ver v = some (r, i) := by
      have hver : R.ver v = σ.ver v := by simpa [R, hv] using restrict_ver W S σ v
      exact hver.symm.trans hvi
    have hrσ : r ∈ windowRoots σ W := windowRoot_of_ver W σ hv hvσ
    have he : R.ends.lookup r = σ.ends.lookup r := by
      simp [R, IsolationMonitoring.Optimal.SI.ChainWindow.restrict, restrict,
        tableEnds_lookup, hrσ]
    simp [R', T, OneKey.Core.moved, he]
  · intro p q hp hq
    have support : ∀ z, z ∈ interfaceRoots R' W S' → z ∈ interfaceRoots σ W S := by
      intro z hz
      rw [interfaceRoots] at hz
      rw [List.mem_dedup] at hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨v, hv, i, hvi⟩ := mem_windowRoots W R' hz
        have hver : R'.ver v = σ.ver v := by
          dsimp [R']
          simpa [R, hv] using restrict_ver W S σ v
        have hvσ : σ.ver v = some (z, i) := hver.symm.trans hvi
        apply List.mem_dedup.mpr
        exact List.mem_append.mpr (Or.inl (windowRoot_of_ver W σ hv hvσ))
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        obtain ⟨t, ht, htx⟩ := List.mem_filterMap.mp hx
        rcases hS' t ht with hts | htS
        · subst t
          rw [OneKey.Core.cur_moved, Function.update_self] at htx
          obtain rfl := Option.some.inj htx
          exact hy
        · by_cases e : t = s
          · subst t
            rw [OneKey.Core.cur_moved, Function.update_self] at htx
            obtain rfl := Option.some.inj htx
            exact hy
          · rw [OneKey.Core.cur_moved, Function.update_of_ne e] at htx
            have hcurt : R.cur t = σ.cur t := restrict_cur_eq W S σ htS
            exact currentRoot_interface W S σ htS (hcurt.symm.trans htx)
    have hpσ := support p hp
    have hqσ := support q hq
    simp [R', T, OneKey.Core.before_moved]
    exact restrict_join W S σ hy hpσ hqσ hcur hcurRoot

/-- The restricted and full chain steps agree on acceptance when all reads are in the window. -/
theorem step_isSome (W : List ν) (S : List ℕ) (σ : Core ν) (a : Arrival Unit ν)
    (hcurMissing : ∀ s, s ∉ S → σ.cur s = none)
    (ha : ∀ kv ∈ a.txn.extReads, kv.2 ∈ W)
    (hfresh : ∀ c, a.txn.lastWrite () = some c → σ.ver c = none ∧ c ∉ W) :
    ((IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).step a).isSome =
      (σ.step a).isSome := by
  let R := IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ
  have hrread : R.readEntries a = σ.readEntries a := restrict_readEntries W S σ a ha
  cases hr : σ.readEntries a with
  | nil =>
    cases hw : a.txn.lastWrite () with
    | none =>
      rw [Core.step_nil_none hr hw]
      rw [Core.step_nil_none (hrread.trans hr) hw]
      rfl
    | some c =>
      have hcR : R.ver c = none := by
        rw [restrict_ver W S σ c]
        simp [(hfresh c hw).2]
      rw [Core.step_nil_some hr hw]
      rw [Core.step_nil_some (hrread.trans hr) hw]
      rfl
  | cons y ys =>
    have hy : y ∈ σ.readEntries a := by rw [hr]; simp
    have hyW : y.1 ∈ windowRoots σ W := by
      obtain ⟨v, hv, he⟩ := Core.mem_readEntries.mp hy
      exact windowRoot_of_ver W σ (ha ((), v) hv) he
    have hblocked : R.blocked a.sid y = σ.blocked a.sid y := by
      apply restrict_blocked W S σ (s := a.sid) (fun hs => hcurMissing a.sid hs) ha hy
    have hrR : R.readEntries a = y :: ys := hrread.trans hr
    rw [Core.step_cons hr, Core.step_cons hrR]
    cases hall : ys.all (fun z => decide (z = y)) with
    | false => simp
    | true =>
      rw [Core.move, Core.move, hblocked]
      cases hb : σ.blocked a.sid y with
      | true => simp
      | false =>
        have hcur : R.cur a.sid = σ.cur a.sid := by
          by_cases hs : a.sid ∈ S
          · exact restrict_cur_eq W S σ hs
          · rw [restrict_cur W S σ a.sid]
            simp [hs, (hcurMissing a.sid hs).symm]
        simp
        cases hw : a.txn.lastWrite () with
        | none => simp
        | some c =>
          have hlast : R.len y.1 = σ.len y.1 := by
            dsimp [R]
            simp [restrict_len W S σ y.1, hyW]
          by_cases hlt : y.2 + 1 < σ.len y.1 <;> simp [hlast, hlt]

private theorem restrict_same_window (W : List ν) (S : List ℕ) (S' : List ℕ) (σ : Core ν)
    (hcur : ∀ t, (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).cur t =
      σ.cur t) :
    IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S'
        (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ) =
      IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S' σ := by
  let R := IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ
  have hver : ∀ v, v ∈ W → R.ver v = σ.ver v := by
    intro v hv
    rw [restrict_ver W S σ v, ite_eq_left hv]
  have hfilter : W.filterMap R.ver = W.filterMap σ.ver :=
    filterMap_congr R.ver σ.ver W hver
  have hwr : windowRoots R W = windowRoots σ W := by
    simp [windowRoots, hfilter]
  have hcurEntries : currentEntries R S' = currentEntries σ S' := by
    unfold currentEntries
    apply filterMap_congr
    intro t ht
    exact hcur t
  have hir : interfaceRoots R W S' = interfaceRoots σ W S' := by
    simp [interfaceRoots, hwr, hcurEntries]
  apply restrict_congr (W := W) (S := S') R σ
  · intro v hv
    exact hver v hv
  · intro t ht
    exact hcur t
  · intro r hr
    have hr' : r ∈ windowRoots σ W := by simpa [hwr] using hr
    simp [R, IsolationMonitoring.Optimal.SI.ChainWindow.restrict, restrict,
      tableEnds_lookup, hr']
  · intro p q hp hq
    have support : ∀ z, z ∈ interfaceRoots R W S' →
        z ∈ interfaceRoots σ W S := by
      intro z hz
      rw [interfaceRoots] at hz
      rw [List.mem_dedup] at hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨v, hv, i, hvi⟩ := mem_windowRoots W R hz
        have hvi' : σ.ver v = some (z, i) := by
          rw [restrict_ver W S σ v, ite_eq_left hv] at hvi
          exact hvi
        exact List.mem_dedup.mpr (List.mem_append.mpr (Or.inl
          (windowRoot_of_ver W σ hv hvi')))
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        obtain ⟨t, ht, htx⟩ := List.mem_filterMap.mp hx
        have hts : t ∈ S := by
          by_contra hts
          rw [restrict_cur W S σ t, ite_eq_right hts] at htx
          cases htx
        have hfull : σ.cur t = some x := (hcur t).symm.trans htx
        exact currentRoot_interface W S σ hts hfull
    have hp' := support p hp
    have hq' := support q hq
    rw [restrict_before W S σ p q]
    simp [hp', hq']

private theorem restrict_newChild (d : ℕ) (W : List ν) (S : List ℕ) (σ : Core ν)
    (a : Arrival Unit ν) {y : ν × ℕ} {c : ν}
    (hw : a.txn.lastWrite () = some c)
    (hyroot : y.1 ∈ windowRoots σ W)
    (hyroot' : y.1 ∈ interfaceRoots σ W S)
    (hcur : ∀ t, (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).cur t =
      σ.cur t)
    (hcurMissing : ∀ t, t ∉ S → σ.cur t = none)
    (S' : List ℕ) (hS' : ∀ t, t ∈ S' → t = a.sid ∨ t ∈ S) :
    let W' := nextWindow d W a
    IsolationMonitoring.Optimal.SI.ChainWindow.restrict W' S'
        (((IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).moved a.sid y).newChild
          a.sid y c) =
      IsolationMonitoring.Optimal.SI.ChainWindow.restrict W' S'
        ((σ.moved a.sid y).newChild a.sid y c) := by
  let R := IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ
  let W' := nextWindow d W a
  apply restrict_congr (W := W') (S := S')
    ((R.moved a.sid y).newChild a.sid y c) ((σ.moved a.sid y).newChild a.sid y c)
  · intro v hv
    by_cases e : v = c
    · subst v
      simp [OneKey.Core.ver_newChild]
    · have hvW : v ∈ W := mem_nextWindow_of_ne d W a hw hv e
      have hver : R.ver v = σ.ver v := by
        rw [restrict_ver W S σ v, ite_eq_left hvW]
      simp [OneKey.Core.ver_newChild, OneKey.Core.ver_moved, hver, e]
  · intro t ht
    by_cases e : t = a.sid
    · subst t
      simp [OneKey.Core.cur_newChild]
    · have htS : t ∈ S := hS' t ht |>.resolve_left e
      have hct := hcur t
      change R.cur t = σ.cur t at hct
      simp [OneKey.Core.cur_newChild, OneKey.Core.cur_moved, hct, e]
  · intro r hr
    obtain ⟨v, hv, i, hvi⟩ := mem_windowRoots W' ((R.moved a.sid y).newChild a.sid y c) hr
    by_cases e : v = c
    · subst v
      simp only [OneKey.Core.ver_newChild, Function.update_self] at hvi
      obtain ⟨er, ei⟩ := Prod.mk.inj (Option.some.inj hvi)
      subst r
      subst i
      have he : R.ends.lookup y.1 = σ.ends.lookup y.1 := by
        have hrσ : y.1 ∈ windowRoots σ W := hyroot
        simp [R, IsolationMonitoring.Optimal.SI.ChainWindow.restrict, restrict,
          tableEnds_lookup, hrσ]
      simp [OneKey.Core.newChild]
    · have hvW : v ∈ W := mem_nextWindow_of_ne d W a hw hv e
      have hver : R.ver v = σ.ver v := by
        rw [restrict_ver W S σ v, ite_eq_left hvW]
      rw [OneKey.Core.ver_newChild, Function.update_of_ne e] at hvi
      have hvσ : σ.ver v = some (r, i) := hver.symm.trans hvi
      have hrσ : r ∈ windowRoots σ W := windowRoot_of_ver W σ hvW hvσ
      have he : R.ends.lookup r = σ.ends.lookup r := by
        simp [R, IsolationMonitoring.Optimal.SI.ChainWindow.restrict, restrict,
          tableEnds_lookup, hrσ]
      by_cases er : r = y.1
      · subst r
        simp [OneKey.Core.newChild]
      · simp [OneKey.Core.newChild, OneKey.Core.moved, er, he]
  · intro p q hp hq
    have support : ∀ z, z ∈ interfaceRoots
        ((R.moved a.sid y).newChild a.sid y c) W' S' →
        z ∈ interfaceRoots σ W S := by
      intro z hz
      rw [interfaceRoots] at hz
      rw [List.mem_dedup] at hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨v, hv, i, hvi⟩ := mem_windowRoots W'
          ((R.moved a.sid y).newChild a.sid y c) hz
        by_cases e : v = c
        · subst v
          simp only [OneKey.Core.ver_newChild, Function.update_self] at hvi
          obtain ⟨er, ei⟩ := Prod.mk.inj (Option.some.inj hvi)
          subst z
          exact hyroot'
        · have hvW := mem_nextWindow_of_ne d W a hw hv e
          have hver : R.ver v = σ.ver v := by
            rw [restrict_ver W S σ v, ite_eq_left hvW]
          rw [OneKey.Core.ver_newChild, Function.update_of_ne e] at hvi
          apply List.mem_dedup.mpr
          exact List.mem_append.mpr (Or.inl
            (windowRoot_of_ver W σ hvW (hver.symm.trans hvi)))
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        obtain ⟨t, ht, htx⟩ := List.mem_filterMap.mp hx
        by_cases et : t = a.sid
        · subst t
          rw [OneKey.Core.cur_newChild, Function.update_self] at htx
          obtain rfl := Option.some.inj htx
          exact hyroot'
        · have htS : t ∈ S := hS' t ht |>.resolve_left et
          rw [OneKey.Core.cur_newChild, OneKey.Core.cur_moved,
            Function.update_of_ne et, Function.update_of_ne et] at htx
          have hfull : σ.cur t = some x := (hcur t).symm.trans htx
          exact currentRoot_interface W S σ htS hfull
    have hpσ := support p hp
    have hqσ := support q hq
    simp only [OneKey.Core.before_newChild, OneKey.Core.before_moved]
    change R.join a.sid y.1 p q = σ.join a.sid y.1 p q
    apply restrict_join W S σ hyroot' hpσ hqσ (hcur a.sid)
    intro x hx
    by_cases hs : a.sid ∈ S
    · exact currentRoot_interface W S σ hs hx
    · rw [hcurMissing a.sid hs] at hx
      cases hx

private theorem restrict_step (d : ℕ) (W : List ν) (S S' : List ℕ) (σ : Core ν)
    (a : Arrival Unit ν) (hσ : σ.WF)
    (hcur : ∀ t, (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).cur t =
      σ.cur t)
    (hcurMissing : ∀ t, t ∉ S → σ.cur t = none)
    (hcurRoot : ∀ x, σ.cur a.sid = some x → x.1 ∈ interfaceRoots σ W S)
    (hS' : ∀ t, t ∈ S' → t = a.sid ∨ t ∈ S)
    (hs : a.sid ∈ S') (hW : W.length ≤ d)
    (ha : ∀ kv ∈ a.txn.extReads, kv.2 ∈ W)
    (hfresh : ∀ c, a.txn.lastWrite () = some c → σ.ver c = none ∧ c ∉ W) :
    ((IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).step a).map
        (fun τ => IsolationMonitoring.Optimal.SI.ChainWindow.restrict
          (nextWindow d W a) S' τ) =
      (σ.step a).map (fun τ =>
        IsolationMonitoring.Optimal.SI.ChainWindow.restrict (nextWindow d W a) S' τ) := by
  let R := IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ
  have hrread : R.readEntries a = σ.readEntries a := restrict_readEntries W S σ a ha
  cases hr : σ.readEntries a with
  | nil =>
    cases hw : a.txn.lastWrite () with
    | none =>
      have hW' : nextWindow d W a = W := by
        simp [nextWindow, hw, List.take_of_length_le hW]
      rw [Core.step_nil_none hr hw, Core.step_nil_none (hrread.trans hr) hw]
      simp only [Option.map_some]
      rw [hW']
      exact congrArg some (restrict_same_window W S S' σ hcur)
    | some c =>
      have hc := hfresh c hw
      have hW' : ∀ v, v ∈ nextWindow d W a → v = c ∨ v ∈ W := by
        intro v hv
        by_cases e : v = c
        · exact Or.inl e
        · exact Or.inr (mem_nextWindow_of_ne d W a hw hv e)
      rw [Core.step_nil_some hr hw, Core.step_nil_some (hrread.trans hr) hw]
      simp only [Option.map_some]
      exact congrArg some (restrict_newRoot W S (nextWindow d W a) S' σ hσ hc.1 hW'
        hS' hcur hcurRoot)
  | cons y ys =>
    have hy : y ∈ σ.readEntries a := by rw [hr]; simp
    have hyW : y.1 ∈ windowRoots σ W := by
      obtain ⟨v, hv, he⟩ := Core.mem_readEntries.mp hy
      exact windowRoot_of_ver W σ (ha ((), v) hv) he
    have hblocked : R.blocked a.sid y = σ.blocked a.sid y := by
      apply restrict_blocked W S σ (s := a.sid) (fun hs => hcurMissing a.sid hs) ha hy
    have hrR : R.readEntries a = y :: ys := hrread.trans hr
    rw [Core.step_cons hr, Core.step_cons hrR]
    cases hall : ys.all (fun z => decide (z = y)) with
    | false => simp
    | true =>
      rw [Core.move, Core.move, hblocked]
      cases hb : σ.blocked a.sid y with
      | true => simp
      | false =>
        have hcurSid : R.cur a.sid = σ.cur a.sid := by
          by_cases hs' : a.sid ∈ S
          · exact restrict_cur_eq W S σ hs'
          · rw [restrict_cur W S σ a.sid]
            simp [hs', (hcurMissing a.sid hs').symm]
        cases hw : a.txn.lastWrite () with
        | none =>
          have hW' : nextWindow d W a = W := by
            simp [nextWindow, hw, List.take_of_length_le hW]
          simp [hW']
          exact restrict_moved W S σ
            (by exact List.mem_dedup.mpr (List.mem_append.mpr (Or.inl hyW)))
            hcurSid hcurRoot S' hS' hs
        | some c =>
          have hc := hfresh c hw
          have hlast : R.len y.1 = σ.len y.1 := by
            rw [restrict_len W S σ y.1, ite_eq_left hyW]
          by_cases hlt : y.2 + 1 < σ.len y.1
          · simp [hlast, hlt]
          · have hyroot : y.1 ∈ interfaceRoots σ W S := by
              exact List.mem_dedup.mpr (List.mem_append.mpr (Or.inl hyW))
            simp [hlast, hlt]
            exact restrict_newChild d W S σ a hw hyW hyroot hcur hcurMissing S' hS'

private theorem current_missing {l : List (Arrival Unit ν)} {σ : Core ν}
    (hl : Admissible.noLateWriter l) (hr : (OneKey.checker ν).run l = some σ) :
    ∀ s, s ∉ sessionIds l → σ.cur s = none := by
  have hs := OneKey.state_size hl hr
  intro s hsid
  cases hcur : σ.cur s with
  | none => rfl
  | some x =>
    exfalso
    have hmem : s ∈ σ.sessions.keys := by
      exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hcur)
    have hsub := hs.2.2.2.1 hmem
    have hlist : s ∈ l.map Arrival.sid := List.mem_toFinset.mp hsub
    exact hsid ((mem_sessionIds l s).mpr hlist)

private theorem restrict_cur_all {σ : Core ν}
    (S : List ℕ) (W : List ν) (hcurMissing : ∀ s, s ∉ S → σ.cur s = none) :
    ∀ s, (IsolationMonitoring.Optimal.SI.ChainWindow.restrict W S σ).cur s = σ.cur s := by
  intro s
  by_cases hs : s ∈ S
  · exact restrict_cur_eq W S σ hs
  · rw [restrict_cur W S σ s]
    simp [hs, (hcurMissing s hs).symm]

private theorem fresh_write {d : ℕ} {l : List (Arrival Unit ν)} {a : Arrival Unit ν}
    {σ : Core ν} (hl : Admissible.stale d (l ++ [a]))
    (hr : (OneKey.checker ν).run l = some σ) :
    ∀ c, a.txn.lastWrite () = some c →
      σ.ver c = none ∧ c ∉ (Staleness.versions l ()).take d := by
  have hlp := hl.of_prefix (List.prefix_append l [a])
  obtain ⟨lab, hi⟩ := (OneKey.run_spec hlp.1.noLateWriter).2 σ hr
  intro c hw
  refine ⟨hi.fresh hl.1.noLateWriter hw, ?_⟩
  intro hc
  obtain ⟨b, hb, hbw⟩ := Staleness.mem_versions.mp (List.mem_of_mem_take hc)
  exact (differentiated_ofTrace_concat_iff.mp hl.1.1).2 b hb () c hbw hw

/-- The state obtained by restricting the one-key chain state to the arrival window. -/
def expectedState (d : ℕ) (l : List (Arrival Unit ν)) :
    Option (State (ν := ν)) :=
  (OneKey.checker ν).run l |>.map fun σ =>
    ⟨sessionIds l, (Staleness.versions l ()).take d,
      IsolationMonitoring.Optimal.SI.ChainWindow.restrict
        ((Staleness.versions l ()).take d) (sessionIds l) σ⟩

/-- The window checker state equals the restricted full chain state on stale inputs. -/
theorem run_eq_restrict (d : ℕ) (l : List (Arrival Unit ν))
    (hl : Admissible.stale d l) :
    (checker d).run l = expectedState d l := by
  induction l using List.reverseRecOn with
  | nil => simp [expectedState, sessionIds, ChainWindow.checker, OneKey.checker,
      OneKey.Core.empty, restrict, tableVersions, tableEnds, tableSessions]
  | append_singleton l a ih =>
    have hlp := hl.of_prefix (List.prefix_append l [a])
    have hi := ih hlp
    rw [OnlineChecker.run_concat]
    change (checker d).step ((checker d).run l) a = expectedState d (l ++ [a])
    unfold expectedState
    rw [OnlineChecker.run_concat]
    cases hr : (OneKey.checker ν).run l with
    | none =>
      have hleft : (checker d).run l = none := by
        simpa [expectedState, hr] using hi
      rw [hleft]
      simp [ChainWindow.checker, OneKey.checker]
    | some σ =>
      have hleft : (checker d).run l = some ⟨sessionIds l,
          (Staleness.versions l ()).take d,
          IsolationMonitoring.Optimal.SI.ChainWindow.restrict
            ((Staleness.versions l ()).take d) (sessionIds l) σ⟩ := by
        simpa [expectedState, hr]
          using hi
      rw [hleft]
      have hσ := OneKey.wf_run hlp.1.noLateWriter hr
      have hm := current_missing hlp.1.noLateWriter hr
      let S := sessionIds l
      let W := (Staleness.versions l ()).take d
      have hcur := restrict_cur_all (σ := σ) S W hm
      have hcurRoot : ∀ x, σ.cur a.sid = some x → x.1 ∈ interfaceRoots σ W S := by
        intro x hx
        by_cases hs : a.sid ∈ S
        · exact currentRoot_interface W S σ hs hx
        · exact False.elim (by rw [hm a.sid hs] at hx; cases hx)
      have hS' : ∀ t, t ∈ sessionIds (l ++ [a]) → t = a.sid ∨ t ∈ S := by
        intro t ht
        rw [sessionIds_concat] at ht
        by_cases hs : a.sid ∈ S
        · rw [ite_eq_left hs] at ht
          exact Or.inr ht
        · rw [ite_eq_right hs] at ht
          simpa using ht
      have hs' : a.sid ∈ sessionIds (l ++ [a]) := by
        rw [sessionIds_concat]
        by_cases hs : a.sid ∈ sessionIds l
        · rw [ite_eq_left hs]
          exact hs
        · rw [ite_eq_right hs]
          simp
      have hW : W.length ≤ d := by
        dsimp [W]
        exact List.length_take_le d _
      have ha : ∀ kv ∈ a.txn.extReads, kv.2 ∈ W := by
        simpa [W] using hl.2 l a (List.prefix_refl _)
      have hfresh := fresh_write hl hr
      have hstep := restrict_step d W S (sessionIds (l ++ [a])) σ a hσ hcur hm hcurRoot
        hS' hs' hW ha hfresh
      have hmap := congrArg (fun o => o.map (fun τ : Core ν =>
          (⟨sessionIds (l ++ [a]), nextWindow d W a,
            τ⟩ : State (ν := ν)))) hstep
      have hSessions :
          (if a.sid ∈ sessionIds l then sessionIds l else a.sid :: sessionIds l) =
            sessionIds (l ++ [a]) := (sessionIds_concat l a).symm
      simpa [ChainWindow.checker, OneKey.checker, S, W, nextWindow_versions,
        Function.comp_def, hSessions] using hmap

private theorem state_form {d : ℕ} {l : List (Arrival Unit ν)}
    {p : State (ν := ν)} (hl : Admissible.stale d l)
    (hr : (checker d).run l = some p) :
    ∃ σ, (OneKey.checker ν).run l = some σ ∧
      p = ⟨sessionIds l, (versions l ()).take d,
        restrict ((versions l ()).take d) (sessionIds l) σ⟩ := by
  have he := run_eq_restrict d l hl
  rw [hr] at he
  cases hf : (OneKey.checker ν).run l with
  | none => simp [expectedState, hf] at he
  | some σ =>
    refine ⟨σ, rfl, ?_⟩
    rw [expectedState, hf] at he
    exact Option.some.inj he

omit [DecidableEq ν] in
private theorem mem_sessionIds' (l : List (Arrival Unit ν)) (s : ℕ) :
    s ∈ sessionIds l ↔ s ∈ l.map Arrival.sid := by
  simp [sessionIds]

private theorem roots_card_le {W : List ν} {σ : Core ν} :
    (windowRoots σ W).toFinset.card ≤ W.length := by
  have hnodup : (windowRoots σ W).Nodup := by
    unfold windowRoots
    exact List.nodup_dedup _
  have hsub : (windowRoots σ W).toFinset ⊆
      ((W.filterMap σ.ver).map Prod.fst).toFinset := by
    intro r hr
    have hr' : r ∈ windowRoots σ W := List.mem_toFinset.mp hr
    unfold windowRoots at hr'
    exact List.mem_toFinset.mpr (List.mem_dedup.mp hr')
  calc
    (windowRoots σ W).toFinset.card ≤
        ((W.filterMap σ.ver).map Prod.fst).toFinset.card := Finset.card_le_card hsub
    _ ≤ ((W.filterMap σ.ver).map Prod.fst).length := List.toFinset_card_le _
    _ = (W.filterMap σ.ver).length := List.length_map _
    _ ≤ W.length := List.length_filterMap_le _ _

private theorem roots_length_le {W : List ν} {σ : Core ν} :
    (windowRoots σ W).length ≤ W.length := by
  rw [← List.toFinset_card_of_nodup (by
    unfold windowRoots
    exact List.nodup_dedup _)]
  exact roots_card_le

/-- The accepted window state has bounded tables and a bounded interface relation. -/
theorem state_size {d : ℕ} {l : List (Arrival Unit ν)}
    {p : State (ν := ν)} (hl : Admissible.stale d l)
    (hr : (checker d).run l = some p) :
    p.window.length ≤ d ∧
      p.window = (versions l ()).take d ∧
      p.core.versions.keys.card ≤ d ∧
      p.core.ends.keys.card ≤ d ∧
      p.core.sessions.keys ⊆ (l.map Arrival.sid).toFinset ∧
      p.sessions.Nodup ∧
      p.core.pairs.card ≤ (d + p.sessions.length) ^ 2 := by
  obtain ⟨σ, _, rfl⟩ := state_form hl hr
  let W := (versions l ()).take d
  let S := sessionIds l
  have hW : W.length ≤ d := by
    dsimp [W]
    exact List.length_take_le d _
  have hroots : (windowRoots σ W).length ≤ d := roots_length_le.trans hW
  have hver : ∀ v, (restrict W S σ).ver v = if v ∈ W then σ.ver v else none :=
    fun v => restrict_ver W S σ v
  have hver_keys : (restrict W S σ).versions.keys ⊆ W.toFinset := by
    intro v hv
    obtain ⟨x, hx⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hv)
    have hv' : (restrict W S σ).ver v = some x := hx
    rw [hver v] at hv'
    by_cases h : v ∈ W
    · exact List.mem_toFinset.mpr h
    · simp [h] at hv'
  have hends_keys : (restrict W S σ).ends.keys ⊆ (windowRoots σ W).toFinset := by
    intro r hr
    obtain ⟨i, hi⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hr)
    have hlen : (restrict W S σ).len r ≠ 0 := by
      simp [OneKey.Core.len, hi]
    by_contra hroot
    have hroot' : r ∉ windowRoots σ W := by simpa using hroot
    rw [restrict_len W S σ r, ite_eq_right hroot'] at hlen
    exact hlen rfl
  have hcur_keys : (restrict W S σ).sessions.keys ⊆ (l.map Arrival.sid).toFinset := by
    intro s hs
    obtain ⟨x, hx⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hs)
    have hcur : (restrict W S σ).cur s = some x := hx
    by_cases hS : s ∈ S
    · exact List.mem_toFinset.mpr ((mem_sessionIds' l s).mp hS)
    · rw [restrict_cur W S σ s, ite_eq_right hS] at hcur
      cases hcur
  have hpairs : (restrict W S σ).pairs ⊆
      (interfaceRoots σ W S).toFinset ×ˢ (interfaceRoots σ W S).toFinset := by
    intro pq hp
    have hp' := Finset.mem_filter.mp hp
    exact Finset.mk_mem_product (List.mem_toFinset.mpr hp'.2.1)
      (List.mem_toFinset.mpr hp'.2.2)
  have hinter : (interfaceRoots σ W S).toFinset ⊆
      (windowRoots σ W).toFinset ∪ ((currentEntries σ S).map Prod.fst).toFinset := by
    intro r hr
    have hr' : r ∈ interfaceRoots σ W S := List.mem_toFinset.mp hr
    unfold interfaceRoots at hr'
    rw [List.mem_dedup] at hr'
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact Finset.mem_union.mpr (Or.inl (List.mem_toFinset.mpr hr'))
    · exact Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr hr'))
  have hinterface : (interfaceRoots σ W S).toFinset.card ≤ d + S.length := by
    calc
      (interfaceRoots σ W S).toFinset.card ≤
          (windowRoots σ W).toFinset.card +
            ((currentEntries σ S).map Prod.fst).toFinset.card :=
        (Finset.card_le_card hinter).trans (Finset.card_union_le _ _)
      _ ≤ (windowRoots σ W).length + (currentEntries σ S).length := by
        apply Nat.add_le_add
        · exact List.toFinset_card_le _
        · simpa using List.toFinset_card_le ((currentEntries σ S).map Prod.fst)
      _ ≤ d + S.length := by
        apply Nat.add_le_add hroots
        exact List.length_filterMap_le _ _
  refine ⟨hW, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_le_card hver_keys).trans
      ((List.toFinset_card_le _).trans hW)
  · exact (Finset.card_le_card hends_keys).trans
      ((List.toFinset_card_le _).trans hroots)
  · exact hcur_keys
  · exact List.nodup_dedup _
  · calc
      (restrict W S σ).pairs.card ≤
          ((interfaceRoots σ W S).toFinset ×ˢ (interfaceRoots σ W S).toFinset).card :=
        Finset.card_le_card hpairs
      _ = (interfaceRoots σ W S).toFinset.card ^ 2 := by
        rw [Finset.card_product, pow_two]
      _ ≤ (d + S.length) ^ 2 := Nat.pow_le_pow_left hinterface 2

/-- The window checker monitors a level at least SI on stale inputs. -/
theorem monitors (d : ℕ) {I : Level} (hI : .si ≤ I) :
    (checker (ν := ν) d).Monitors I (Admissible.stale d) := by
  intro l hl
  have hver : (checker (ν := ν) d).verdictAfter l =
      (OneKey.checker ν).verdictAfter l := by
    unfold OnlineChecker.verdictAfter
    change ((checker (ν := ν) d).run l).isSome =
      ((OneKey.checker ν).run l).isSome
    rw [run_eq_restrict d l hl]
    cases h : (OneKey.checker ν).run l with
    | none =>
      simp [expectedState, h]
    | some σ =>
      simp [expectedState, h]
  rw [hver]
  exact ⟨fun hv =>
      ((OneKey.monitors_ser l hl.1.noLateWriter).mp hv).mono (Level.le_ser I),
    fun hs => (OneKey.monitors_si l hl.1.noLateWriter).mpr (hs.mono hI)⟩


end IsolationMonitoring.Optimal.SI.ChainWindow
