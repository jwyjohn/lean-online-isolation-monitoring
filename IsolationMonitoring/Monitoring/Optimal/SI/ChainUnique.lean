module

public import IsolationMonitoring.Monitoring.Optimal.SI.ChainProbe

/-!
# Uniqueness of the state of the one-key checker

Assume infinitely many values and inputs without a late writer. `Agree.eq` shows that
two successful runs with the same verdicts on all common admissible continuations give equal
states. The order of the chains determines which versions belong to the same chain.
The strict order of the versions then determines each index and thus each chain length.
The tests in `Agree.current` and `Agree.blocked` determine each session entry.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SI.OneKey

variable {ν : Type} {σ τ : Core ν}

namespace Agree

variable [DecidableEq ν] [Infinite ν] {l k : List (Arrival Unit ν)} {a b r q : ν}
  {x x' y y' : ν × ℕ} {s i : ℕ} (h : Agree l k σ τ)

include h

theorem entry (ha : σ.ver a = some x) : ∃ x', τ.ver a = some x' := by
  cases he : τ.ver a with
  | none => rw [(h.version a).mpr he] at ha; cases ha
  | some y => exact ⟨y, rfl⟩

/-- Assume infinitely many values.
Two versions in one chain stay in one chain. -/
theorem same_chain (ha : σ.ver a = some x) (ha' : τ.ver a = some x')
    (hb : σ.ver b = some y) (hb' : τ.ver b = some y') (he : x.1 = y.1) : x'.1 = y'.1 :=
  h.symm.wf.rootLe_antisymm ((h.chain ha ha' hb hb').mp (Or.inl he))
    ((h.chain hb hb' ha ha').mp (Or.inl he.symm))

/-- Assume infinitely many values.
Each index in the first run is a lower bound for the index in the second run.
Each preceding version also has to precede this version in the second run. -/
theorem index_le (ha : σ.ver a = some (r, i)) (ha' : τ.ver a = some x') : i ≤ x'.2 := by
  induction i generalizing a x' with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    obtain ⟨b, hb⟩ := h.wf.len_ver (Nat.lt_trans (Nat.lt_succ_self i) (h.wf.ver_lt_len ha))
    obtain ⟨y', hb'⟩ := h.entry hb
    have he := h.same_chain hb hb' ha ha' rfl
    have hlt : τ.lt y' x' = true := by
      rw [← h.lt hb hb' ha ha']
      exact Core.lt_iff.mpr (Or.inl ⟨rfl, Nat.lt_succ_self i⟩)
    have hlt' : y'.2 < x'.2 :=
      ((Core.lt_iff.mp hlt).resolve_right fun hn => hn.1 he).2
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih hb hb') hlt')

theorem index (ha : σ.ver a = some x) (ha' : τ.ver a = some x') : x.2 = x'.2 :=
  Nat.le_antisymm (h.index_le (r := x.1) (i := x.2) ha ha')
    (h.symm.index_le (r := x'.1) (i := x'.2) ha' ha)

/-- Assume infinitely many values.
The first version names its chain, so each version has the same chain name in both runs. -/
theorem root (ha : σ.ver a = some x) (ha' : τ.ver a = some x') : x.1 = x'.1 := by
  have hr := h.wf.ver_root_some (r := x.1) (d := x.2) ha
  obtain ⟨⟨q, i⟩, hr'⟩ := h.entry hr
  have he : 0 = i := h.index hr hr'
  subst i
  exact (h.symm.wf.ver_root hr').trans (h.same_chain hr hr' ha ha' rfl)

theorem ver : σ.ver = τ.ver := by
  funext a
  cases ha : σ.ver a with
  | none => exact ((h.version a).mp ha).symm
  | some x =>
    obtain ⟨x', ha'⟩ := h.entry ha
    rw [ha', Prod.ext (h.root ha ha') (h.index ha ha')]

theorem len_le (r : ν) : σ.len r ≤ τ.len r := by
  by_contra hn
  obtain ⟨a, ha⟩ := h.wf.len_ver (Nat.lt_of_not_ge hn)
  rw [h.ver] at ha
  exact Nat.lt_irrefl _ (h.symm.wf.ver_lt_len ha)

theorem before_imp (hb : σ.before r q = true) : τ.before r q = true := by
  obtain ⟨hr, hq⟩ := h.wf.before_root hb
  have hn : r ≠ q := fun e => by rw [e, h.wf.before_irrefl] at hb; cases hb
  have he := h.lt hr (h.ver ▸ hr : τ.ver r = some (r, 0))
    hq (h.ver ▸ hq : τ.ver q = some (q, 0))
  simpa [Core.lt, hn, hb] using he.symm

theorem before : σ.before = τ.before := by
  funext r q
  have h₁ := h.before_imp (r := r) (q := q)
  have h₂ := h.symm.before_imp (r := r) (q := q)
  cases h₃ : σ.before r q <;> cases h₄ : τ.before r q <;> simp_all

/-- Assume infinitely many values. In the second run, the same session has a current
version in the same chain or a later chain. -/
theorem cur_root (hx : σ.cur s = some x) :
    ∃ y, τ.cur s = some y ∧ σ.rootLe x.1 y.1 := by
  obtain ⟨a, ha⟩ := h.wf.cur_ver hx
  have ha' : τ.ver a = some x := by rw [← h.ver]; exact ha
  obtain ⟨y, hy, hr⟩ := (h.current ha ha' s).mp ⟨x, hx, Or.inl rfl⟩
  refine ⟨y, hy, ?_⟩
  rw [Core.rootLe, h.before]
  exact hr

theorem cur_le (hx : σ.cur s = some x) (hy : τ.cur s = some y) (he : x.1 = y.1) :
    y.2 ≤ x.2 := by
  obtain ⟨a, ha⟩ := h.wf.cur_ver hx
  have ha' : τ.ver a = some x := by rw [← h.ver]; exact ha
  have hb := h.blocked ha ha' s
  simp only [Core.blocked, hx, hy] at hb
  exact Core.le_of_lt_eq_false (hb.symm.trans (by simp [Core.lt])) he

/-- Assume infinitely many values.
The current versions have the same chain, and neither index is smaller. -/
theorem cur_some (hx : σ.cur s = some x) : τ.cur s = some x := by
  obtain ⟨y, hy, hxy⟩ := h.cur_root hx
  obtain ⟨x', hx', hyx⟩ := h.symm.cur_root hy
  obtain rfl := Option.some.inj (hx.symm.trans hx')
  rw [Core.rootLe, ← h.before] at hyx
  have he := h.wf.rootLe_antisymm hxy hyx
  have hi := Nat.le_antisymm (h.symm.cur_le hy hx he.symm) (h.cur_le hx hy he)
  rw [Prod.ext he hi, hy]

theorem cur : σ.cur = τ.cur := by
  funext s
  cases hx : σ.cur s with
  | some x => exact (h.cur_some hx).symm
  | none =>
    cases hy : τ.cur s with
    | none => rfl
    | some y => rw [h.symm.cur_some hy] at hx; cases hx

/-- With infinitely many values, equal verdicts on all common admissible continuations
determine the whole state after a successful run without a late writer. -/
theorem eq : σ = τ :=
  Core.ext h.ver (funext fun r => Nat.le_antisymm (h.len_le r) (h.symm.len_le r)) h.before h.cur

end Agree

end IsolationMonitoring.Optimal.SI.OneKey
