module

public import IsolationMonitoring.Monitoring.Optimal.SI.Chain

/-!
# States of the chain checker

This file gives the properties of a state of the chain checker that do not depend on a history.

## Main definitions

* `Chain.Core.WF σ`: the state `σ` is well-formed. The entries of the versions are different. The
  indices of each chain are the numbers below its length, and the first version of a chain is
  its name. The relation `before` is a strict partial order on the first versions. The entry of
  each session is the entry of a version.
* `Chain.LabLe b x y`: the label `x` precedes or equals `y`. A label is a chain and a
  position. The relation `b` gives the order of the chains. `none` is the least element.
* `Chain.Core.bound σ s`: the reader position for the current version of session `s`, or `none`.

## Main statements

* `Chain.Core.lt_iff`, `Chain.Core.link_iff`, `Chain.Core.join_iff`: the three orders as
  propositions.
* `Chain.Core.WF.mem_ends` and `Chain.Core.WF.pairs_subset`: only first versions have a
  last index in the map or occur in the pairs of the order.
* `Chain.Core.WF.len_le`: each chain length is at most the number of stored versions.
* `Chain.Core.WF.join_irrefl`, `Chain.Core.WF.join_trans`: the order `join` is a strict partial
  order if the chain of `r` is not before the chain of the session.
* `Chain.Core.wf_empty`, `Chain.Core.WF.move`, `Chain.Core.WF.newRoot`,
  `Chain.Core.WF.newChild`: the first state is well-formed. A successful move to an existing
  entry preserves this property. New versions must be fresh. A child must extend the last
  version of its chain.
* `Chain.Core.step_nil_none`, `Chain.Core.step_nil_some`, `Chain.Core.step_cons`: the step for
  the cases of the resolved reads and the write.
-/

@[expose] public section

namespace IsolationMonitoring.Chain

variable {ν : Type}

/-- The label `x` precedes or equals `y`. In one chain the positions can be equal or increase.
The relation `b` gives the chain order. The least element is `none`. -/
def LabLe (b : ν → ν → Bool) (x y : Option (ν × ℕ)) : Prop :=
  match x with
  | none => True
  | some x =>
    match y with
    | none => False
    | some y => (x.1 = y.1 ∧ x.2 ≤ y.2) ∨ b x.1 y.1 = true

theorem LabLe.refl (b : ν → ν → Bool) (x : Option (ν × ℕ)) : LabLe b x x := by
  cases x with
  | none => exact trivial
  | some x => exact Or.inl ⟨rfl, Nat.le_refl _⟩

theorem LabLe.trans {b : ν → ν → Bool}
    (hb : ∀ {p q u}, b p q = true → b q u = true → b p u = true) {x y z : Option (ν × ℕ)}
    (h₁ : LabLe b x y) (h₂ : LabLe b y z) : LabLe b x z := by
  cases x with
  | none => exact trivial
  | some x =>
    cases y with
    | none => exact h₁.elim
    | some y =>
      cases z with
      | none => exact h₂.elim
      | some z =>
        rcases h₁ with ⟨e₁, h₁⟩ | h₁
        · rcases h₂ with ⟨e₂, h₂⟩ | h₂
          · exact Or.inl ⟨e₁.trans e₂, Nat.le_trans h₁ h₂⟩
          · refine Or.inr ?_
            rw [e₁]
            exact h₂
        · rcases h₂ with ⟨e₂, h₂⟩ | h₂
          · refine Or.inr ?_
            rw [← e₂]
            exact h₁
          · exact Or.inr (hb h₁ h₂)

theorem LabLe.mono {b b' : ν → ν → Bool} (hb : ∀ p q, b p q = true → b' p q = true)
    {x y : Option (ν × ℕ)} (h : LabLe b x y) : LabLe b' x y := by
  cases x with
  | none => exact trivial
  | some x =>
    cases y with
    | none => exact h.elim
    | some y => exact h.imp_right (hb _ _)

namespace Core

variable [DecidableEq ν] {σ σ' : Core ν} {s : ℕ} {x y : ν × ℕ} {m t r c u v p q : ν}
  {a : Arrival Unit ν}

/-! ### The orders as propositions -/

/-- Entries in one chain use the order of the indices. Other entries use the chain order. -/
theorem lt_iff : σ.lt x y = true ↔
    (x.1 = y.1 ∧ x.2 < y.2) ∨ (x.1 ≠ y.1 ∧ σ.before x.1 y.1 = true) := by
  unfold lt
  by_cases h : x.1 = y.1 <;> simp [h]

/-- A pair in `link` is an old pair or goes from `m` or a predecessor to `t` or a successor. -/
theorem link_iff : σ.link m t p q = true ↔
    σ.before p q = true ∨ ((p = m ∨ σ.before p m = true) ∧ (q = t ∨ σ.before t q = true)) := by
  simp [link, linkPairs, before, Finset.mem_image, Prod.exists]

/-- A pair in `join` is old or comes from linking the current root of `s` to a different `r`. -/
theorem join_iff : σ.join s r p q = true ↔ σ.before p q = true ∨
    ∃ x, σ.cur s = some x ∧ x.1 ≠ r ∧ (p = x.1 ∨ σ.before p x.1 = true) ∧
      (q = r ∨ σ.before r q = true) := by
  unfold join joinPairs
  cases h : σ.cur s with
  | none => simp [before]
  | some x =>
    by_cases e : x.1 = r
    · simp [e, before]
    · simpa [e, link] using (link_iff (σ := σ) (m := x.1) (t := r) (p := p) (q := q))

theorem before_le_join (h : σ.before p q = true) : σ.join s r p q = true :=
  join_iff.mpr (Or.inl h)

/-- If the session has a current entry with a root other than `r`, `join` puts this
root before `r`. -/
theorem join_cur (hx : σ.cur s = some x) (hne : x.1 ≠ r) : σ.join s r x.1 r = true :=
  join_iff.mpr (Or.inr ⟨x, hx, hne, Or.inl rfl, Or.inl rfl⟩)

theorem blocked_eq_false_iff :
    σ.blocked s y = false ↔ ∀ x, σ.cur s = some x → σ.lt y x = false := by
  unfold blocked
  cases h : σ.cur s <;> simp

theorem blocked_eq_true_iff :
    σ.blocked s y = true ↔ ∃ x, σ.cur s = some x ∧ σ.lt y x = true := by
  unfold blocked
  cases h : σ.cur s <;> simp

/-- For different chains, a false order test on entries gives a false test on their roots. -/
theorem before_eq_false_of_lt_eq_false (h : σ.lt y x = false) (hne : y.1 ≠ x.1) :
    σ.before y.1 x.1 = false := by
  rw [← Bool.not_eq_true] at h ⊢
  exact fun hb => h (lt_iff.mpr (Or.inr ⟨hne, hb⟩))

theorem le_of_lt_eq_false (h : σ.lt y x = false) (he : y.1 = x.1) : x.2 ≤ y.2 := by
  rw [← Bool.not_eq_true, lt_iff] at h
  exact Nat.le_of_not_lt fun hlt => h (Or.inl ⟨he, hlt⟩)

/-- A move succeeds exactly when the test permits it and the result is `moved`. -/
theorem move_eq_some_iff : σ.move s y = some σ' ↔ σ.blocked s y = false ∧ σ' = σ.moved s y := by
  unfold move
  cases hb : σ.blocked s y
  · simp only [Bool.false_eq_true, ite_false, Option.some.injEq, true_and]
    exact eq_comm
  · simp

theorem move_eq_none_iff : σ.move s y = none ↔ σ.blocked s y = true := by
  unfold move
  cases hb : σ.blocked s y <;> simp

/-! ### An upper bound for a session -/

/-- For a current entry `(r, d)`, the bound is `some (r, 2 * d + 1)`.
Without a current entry it is `none`. -/
def bound (σ : Core ν) (s : ℕ) : Option (ν × ℕ) := (σ.cur s).map fun x => (x.1, 2 * x.2 + 1)

/-- After `join`, the session bound precedes or equals `some (r, d)` if `d` covers the
current reader position when the roots agree. -/
theorem labLe_bound_join {d : ℕ} (hx : ∀ x, σ.cur s = some x → x.1 = r → 2 * x.2 + 1 ≤ d) :
    LabLe (σ.join s r) (σ.bound s) (some (r, d)) := by
  cases hc : σ.cur s with
  | none =>
    rw [bound, hc]
    exact trivial
  | some x =>
    rw [bound, hc]
    by_cases e : x.1 = r
    · exact Or.inl ⟨e, hx x hc e⟩
    · exact Or.inr (join_cur (x := x) hc e)

/-! ### Well-formed states -/

/-- The state is well-formed. -/
structure WF (σ : Core ν) : Prop where
  /-- The index of a version is below the length of its chain. -/
  ver_lt_len : ∀ {v r d}, σ.ver v = some (r, d) → d < σ.len r
  /-- Each index below the length of a chain is the index of a version. -/
  len_ver : ∀ {r d}, d < σ.len r → ∃ v, σ.ver v = some (r, d)
  /-- The first version of a chain is the name of the chain. -/
  ver_root : ∀ {v r}, σ.ver v = some (r, 0) → v = r
  /-- Two versions have different entries. -/
  ver_inj : ∀ {v v' x}, σ.ver v = some x → σ.ver v' = some x → v = v'
  /-- The order of the chains is irreflexive. -/
  before_irrefl : ∀ r, σ.before r r = false
  /-- The order of the chains is transitive. -/
  before_trans : ∀ {p q u}, σ.before p q = true → σ.before q u = true → σ.before p u = true
  /-- The order of the chains relates first versions only. -/
  before_root : ∀ {p q}, σ.before p q = true → σ.ver p = some (p, 0) ∧ σ.ver q = some (q, 0)
  /-- The entry of a session is the entry of a version. -/
  cur_ver : ∀ {s x}, σ.cur s = some x → ∃ v, σ.ver v = some x

/-- The chain of a version has a first version. -/
theorem WF.ver_root_some (h : σ.WF) {d : ℕ} (hv : σ.ver v = some (r, d)) :
    σ.ver r = some (r, 0) := by
  obtain ⟨w, hw⟩ := h.len_ver (Nat.lt_of_le_of_lt (Nat.zero_le d) (h.ver_lt_len hv))
  have e := h.ver_root hw
  rw [e] at hw
  exact hw

/-- A value that is not a version is not the name of a chain. -/
theorem WF.len_eq_zero (h : σ.WF) (hc : σ.ver c = none) : σ.len c = 0 := by
  by_contra hne
  obtain ⟨w, hw⟩ := h.len_ver (Nat.pos_of_ne_zero hne)
  have e := h.ver_root hw
  rw [e, hc] at hw
  cases hw

/-- The keys of the map of last indices are exactly the first versions of the chains. -/
theorem WF.mem_ends (h : σ.WF) : r ∈ σ.ends.keys ↔ σ.ver r = some (r, 0) := by
  rw [Finmap.mem_keys, Finmap.mem_iff]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨v, hv⟩ := h.len_ver (r := r) (d := 0) (by simp [len, hi])
    exact h.ver_root_some hv
  · intro hv
    have hpos := h.ver_lt_len hv
    cases he : σ.ends.lookup r with
    | none => simp [len, he] at hpos
    | some i => exact ⟨i, rfl⟩

/-- Both versions of each stored pair are first versions of chains. -/
theorem WF.pairs_subset (h : σ.WF) : σ.pairs ⊆ σ.ends.keys ×ˢ σ.ends.keys := by
  rintro ⟨p, q⟩ hpq
  obtain ⟨hp, hq⟩ := h.before_root (p := p) (q := q) (decide_eq_true hpq)
  exact Finset.mk_mem_product (h.mem_ends.mpr hp) (h.mem_ends.mpr hq)

/-- The length of each chain is at most the number of stored versions. -/
theorem WF.len_le (h : σ.WF) (r : ν) : σ.len r ≤ σ.versions.keys.card := by
  let index := fun v => ((σ.ver v).map Prod.snd).getD 0
  have hs : Finset.range (σ.len r) ⊆ σ.versions.keys.image index := by
    intro d hd
    obtain ⟨v, hv⟩ := h.len_ver (Finset.mem_range.mp hd)
    refine Finset.mem_image.mpr ⟨v, Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hv), ?_⟩
    simp [index, hv]
  exact (Finset.card_range _).symm.trans_le ((Finset.card_le_card hs).trans Finset.card_image_le)

/-- The state before the first arrival is well-formed. -/
theorem wf_empty : (empty : Core ν).WF where
  ver_lt_len h := by simp [empty, ver] at h
  len_ver h := by simp [empty, len] at h
  ver_root h := by simp [empty, ver] at h
  ver_inj h := by simp [empty, ver] at h
  before_irrefl _ := by simp [empty, before]
  before_trans h := by simp [empty, before] at h
  before_root h := by simp [empty, before] at h
  cur_ver h := by simp [empty, cur] at h

/-- In a well-formed state the order after `join` is transitive. -/
theorem WF.join_trans (h : σ.WF) (h₁ : σ.join s r p q = true) (h₂ : σ.join s r q u = true) :
    σ.join s r p u = true := by
  rw [join_iff] at h₁ h₂ ⊢
  rcases h₁ with h₁ | ⟨x, hx, hne, hp, hq⟩
  · rcases h₂ with h₂ | ⟨x', hx', hne', hq', hu⟩
    · exact Or.inl (h.before_trans h₁ h₂)
    · refine Or.inr ⟨x', hx', hne', Or.inr ?_, hu⟩
      rcases hq' with e | hq'
      · rw [← e]
        exact h₁
      · exact h.before_trans h₁ hq'
  · rcases h₂ with h₂ | ⟨x', hx', hne', hq', hu⟩
    · refine Or.inr ⟨x, hx, hne, hp, Or.inr ?_⟩
      rcases hq with e | hq
      · rw [← e]
        exact h₂
      · exact h.before_trans hq h₂
    · exact Or.inr ⟨x, hx, hne, hp, hu⟩

/-- The order `join` is irreflexive if the chain of `r` is not before the chain of the
session. -/
theorem WF.join_irrefl (h : σ.WF)
    (hr : ∀ x, σ.cur s = some x → x.1 ≠ r → σ.before r x.1 = false) (p : ν) :
    σ.join s r p p = false := by
  rw [← Bool.not_eq_true, join_iff]
  rintro (hp | ⟨x, hx, hne, hp, hq⟩)
  · rw [h.before_irrefl] at hp
    cases hp
  · have hf := hr x hx hne
    rw [← Bool.not_eq_true] at hf
    rcases hp with e | hp
    · rcases hq with e' | hq
      · exact hne (e.symm.trans e')
      · exact hf (e ▸ hq)
    · rcases hq with e' | hq
      · exact hf (e' ▸ hp)
      · exact hf (h.before_trans hq hp)

/-- In a well-formed state, let the new lookup preserve all old roots and give `r` the entry
`(r, 0)`. Then `join` relates only first versions in the new lookup. -/
theorem WF.join_root (h : σ.WF) {f : ν → Option (ν × ℕ)}
    (hold : ∀ {w : ν}, σ.ver w = some (w, 0) → f w = some (w, 0)) (hr : f r = some (r, 0))
    (hpq : σ.join s r p q = true) : f p = some (p, 0) ∧ f q = some (q, 0) := by
  rcases join_iff.mp hpq with hpq | ⟨x, hx, -, hp, hq⟩
  · exact ⟨hold (h.before_root hpq).1, hold (h.before_root hpq).2⟩
  · obtain ⟨w, hw⟩ := h.cur_ver hx
    have hxr : σ.ver x.1 = some (x.1, 0) := h.ver_root_some (r := x.1) (d := x.2) hw
    refine ⟨?_, ?_⟩
    · rcases hp with e | hp
      · rw [e]
        exact hold hxr
      · exact hold (h.before_root hp).1
    · rcases hq with e | hq
      · rw [e]
        exact hr
      · exact hold (h.before_root hq).2

/-- The operation `move` keeps a well-formed state, if the new entry is the entry of a
version. -/
theorem WF.move (h : σ.WF) (hy : σ.ver u = some y) (hm : σ.move s y = some σ') : σ'.WF := by
  obtain ⟨hb, rfl⟩ := move_eq_some_iff.mp hm
  have hroot : σ.ver y.1 = some (y.1, 0) := h.ver_root_some (r := y.1) (d := y.2) hy
  refine ⟨h.ver_lt_len, h.len_ver, h.ver_root, h.ver_inj, ?_, ?_, ?_, ?_⟩
  · exact h.join_irrefl fun x hx hne =>
      before_eq_false_of_lt_eq_false (blocked_eq_false_iff.mp hb x hx) (Ne.symm hne)
  · exact fun h₁ h₂ => h.join_trans h₁ h₂
  · exact fun hpq => h.join_root (f := σ.ver) (fun hw => hw) hroot hpq
  · intro s' x hx
    rw [cur_moved] at hx
    by_cases e : s' = s
    · rw [e, Function.update_self] at hx
      exact ⟨u, hy.trans hx⟩
    · rw [Function.update_of_ne e] at hx
      exact h.cur_ver hx

/-- The operation `newRoot` keeps a well-formed state, if the new value is not a version. -/
theorem WF.newRoot (h : σ.WF) (hc : σ.ver c = none) : (σ.newRoot s c).WF := by
  have hne : ∀ {w : ν} {x : ν × ℕ}, σ.ver w = some x → w ≠ c := fun hw e => by
    rw [e, hc] at hw
    cases hw
  have hold : ∀ {w : ν} {x : ν × ℕ}, σ.ver w = some x →
      Function.update σ.ver c (some (c, 0)) w = some x := fun hw => by
    rw [Function.update_of_ne (hne hw)]
    exact hw
  have hbc : ∀ q, σ.before c q = false := fun q => by
    rw [← Bool.not_eq_true]
    exact fun hb => hne (h.before_root hb).1 rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [ver_newRoot, len_newRoot, cur_newRoot, before_newRoot]
  · intro v r d hv
    by_cases e : v = c
    · rw [e, Function.update_self] at hv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
      rw [Function.update_self]
      exact Nat.one_pos
    · rw [Function.update_of_ne e] at hv
      rw [Function.update_of_ne (hne (h.ver_root_some hv))]
      exact h.ver_lt_len hv
  · intro r d hd
    by_cases e : r = c
    · rw [e, Function.update_self] at hd
      refine ⟨c, ?_⟩
      rw [Function.update_self, e, Nat.lt_one_iff.mp hd]
    · rw [Function.update_of_ne e] at hd
      obtain ⟨v, hv⟩ := h.len_ver hd
      exact ⟨v, hold hv⟩
  · intro v r hv
    by_cases e : v = c
    · rw [e, Function.update_self] at hv
      rw [e]
      exact (Prod.mk.inj (Option.some.inj hv)).1
    · rw [Function.update_of_ne e] at hv
      exact h.ver_root hv
  · intro v v' x hv hv'
    by_cases e : v = c
    · by_cases e' : v' = c
      · rw [e, e']
      · rw [e, Function.update_self] at hv
        rw [Function.update_of_ne e', ← hv] at hv'
        exact absurd (h.ver_root hv') e'
    · by_cases e' : v' = c
      · rw [e', Function.update_self] at hv'
        rw [Function.update_of_ne e, ← hv'] at hv
        exact absurd (h.ver_root hv) e
      · rw [Function.update_of_ne e] at hv
        rw [Function.update_of_ne e'] at hv'
        exact h.ver_inj hv hv'
  · exact h.join_irrefl fun x _ _ => hbc x.1
  · exact fun h₁ h₂ => h.join_trans h₁ h₂
  · exact fun hpq => h.join_root (f := Function.update σ.ver c (some (c, 0))) (fun hw => hold hw)
      (Function.update_self ..) hpq
  · intro s' x hx
    by_cases e : s' = s
    · rw [e, Function.update_self] at hx
      refine ⟨c, ?_⟩
      rw [Function.update_self]
      exact hx
    · rw [Function.update_of_ne e] at hx
      obtain ⟨v, hv⟩ := h.cur_ver hx
      exact ⟨v, hold hv⟩

/-- The operation `newChild` keeps a well-formed state, if the new value is not a version and
the version with entry `y` is the last version of its chain. -/
theorem WF.newChild (h : σ.WF) (hy : σ.ver u = some y) (hc : σ.ver c = none)
    (hlast : ¬ y.2 + 1 < σ.len y.1) : (σ.newChild s y c).WF := by
  have hne : ∀ {w : ν} {x : ν × ℕ}, σ.ver w = some x → w ≠ c := fun hw e => by
    rw [e, hc] at hw
    cases hw
  have hold : ∀ {w : ν} {x : ν × ℕ}, σ.ver w = some x →
      Function.update σ.ver c (some (y.1, y.2 + 1)) w = some x := fun hw => by
    rw [Function.update_of_ne (hne hw)]
    exact hw
  have hylen : y.2 < σ.len y.1 := h.ver_lt_len (r := y.1) (d := y.2) hy
  have key : ∀ {w : ν}, σ.ver w = some (y.1, y.2 + 1) → False := fun hw =>
    hlast (h.ver_lt_len hw)
  refine ⟨?_, ?_, ?_, ?_, h.before_irrefl, fun h₁ h₂ => h.before_trans h₁ h₂, ?_, ?_⟩
  all_goals simp only [ver_newChild, len_newChild, cur_newChild, before_newChild]
  · intro v r d hv
    by_cases e : v = c
    · rw [e, Function.update_self] at hv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne e] at hv
      have hd := h.ver_lt_len hv
      by_cases er : r = y.1
      · rw [er, Function.update_self]
        rw [er] at hd
        omega
      · rw [Function.update_of_ne er]
        exact hd
  · intro r d hd
    by_cases er : r = y.1
    · rw [er, Function.update_self] at hd
      by_cases ed : d = y.2 + 1
      · refine ⟨c, ?_⟩
        rw [Function.update_self, er, ed]
      · obtain ⟨v, hv⟩ := h.len_ver (r := y.1) (d := d) (by omega)
        refine ⟨v, ?_⟩
        rw [er]
        exact hold hv
    · rw [Function.update_of_ne er] at hd
      obtain ⟨v, hv⟩ := h.len_ver hd
      exact ⟨v, hold hv⟩
  · intro v r hv
    by_cases e : v = c
    · rw [e, Function.update_self] at hv
      exact absurd (Prod.mk.inj (Option.some.inj hv)).2 (Nat.succ_ne_zero _)
    · rw [Function.update_of_ne e] at hv
      exact h.ver_root hv
  · intro v v' x hv hv'
    by_cases e : v = c
    · by_cases e' : v' = c
      · rw [e, e']
      · rw [e, Function.update_self] at hv
        rw [Function.update_of_ne e', ← hv] at hv'
        exact (key hv').elim
    · by_cases e' : v' = c
      · rw [e', Function.update_self] at hv'
        rw [Function.update_of_ne e, ← hv'] at hv
        exact (key hv).elim
      · rw [Function.update_of_ne e] at hv
        rw [Function.update_of_ne e'] at hv'
        exact h.ver_inj hv hv'
  · intro p q hpq
    have hpq' := h.before_root (p := p) (q := q) hpq
    exact ⟨hold hpq'.1, hold hpq'.2⟩
  · intro s' x hx
    by_cases e : s' = s
    · rw [e, Function.update_self] at hx
      refine ⟨c, ?_⟩
      rw [Function.update_self]
      exact hx
    · rw [Function.update_of_ne e] at hx
      obtain ⟨v, hv⟩ := h.cur_ver hx
      exact ⟨v, hold hv⟩

/-! ### The cases of the step -/

/-- The entries of the resolved reads of an arrival. -/
theorem mem_readEntries :
    y ∈ σ.readEntries a ↔ ∃ v, ((), v) ∈ a.txn.extReads ∧ σ.ver v = some y := by
  simp only [readEntries, List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨⟩, v⟩, hkv, hv⟩
    exact ⟨v, hkv, hv⟩
  · rintro ⟨v, hkv, hv⟩
    exact ⟨((), v), hkv, hv⟩

/-- An arrival without a resolved read and without a write does not change the state. -/
theorem step_nil_none (hr : σ.readEntries a = []) (hw : a.txn.lastWrite () = none) :
    σ.step a = some σ := by
  simp only [step, hr, hw]

/-- An arrival without a resolved read and with a write starts a new chain. -/
theorem step_nil_some (hr : σ.readEntries a = []) (hw : a.txn.lastWrite () = some c) :
    σ.step a = some (σ.newRoot a.sid c) := by
  simp only [step, hr, hw]

/-- The step for an arrival with a resolved read. -/
theorem step_cons {ys : List (ν × ℕ)} (hr : σ.readEntries a = y :: ys) :
    σ.step a =
      if ys.all (fun z => decide (z = y)) then
        (σ.move a.sid y).bind fun σ₁ =>
          match a.txn.lastWrite () with
          | none => some σ₁
          | some c => if y.2 + 1 < σ₁.len y.1 then none else some (σ₁.newChild a.sid y c)
      else none := by
  simp only [step, hr]
  rfl

end Core

end IsolationMonitoring.Chain
