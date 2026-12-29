module

public import IsolationMonitoring.Monitoring.Optimal.Basic
public import IsolationMonitoring.Monitoring.Optimal.Size
public import IsolationMonitoring.Monitoring.Optimal.SER.Correct
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.ProdSigma

/-!
# A quadratic bit bound for the SER checker

`SmallNL` and `Small` restrict the names and the number of versions. For positive `n`,
the length of the input has no limit. `state_size` bounds the number of entries in each
of the three finite sets of an accepted state.

`Core.encode` uses two matrices for the names and three for paths. The first matrix
determines a numbering of at most `n` versions. `usesBits` and `usesBits_noBlindOverwrite`
give an injective code of `5 * n ^ 2 + 1` bits for the states that the checker reaches
on each class. Thus the checker reaches at most `2 ^ (5 * n ^ 2 + 1)` states on each class.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER

open History Admissible

/-- Inputs in `resolvedUpdate` within the limits of `Bounded n`. -/
def SmallNL (n : ℕ) (l : List (Arrival ℕ ℕ)) : Prop := resolvedUpdate l ∧ Bounded n l

/-- Inputs in `noBlindOverwrite` within the limits of `Bounded n`. -/
def Small (n : ℕ) (l : List (Arrival ℕ ℕ)) : Prop := noBlindOverwrite l ∧ Bounded n l

variable {n : ℕ} {l l' : List (Arrival ℕ ℕ)} {c d : Core} {x : Version}

theorem SmallNL.of_prefix (h : SmallNL n l) (hp : l' <+: l) : SmallNL n l' :=
  ⟨h.1.of_prefix hp, h.2.of_prefix hp⟩

theorem Small.of_prefix (h : Small n l) (hp : l' <+: l) : Small n l' :=
  ⟨h.1.of_prefix hp, h.2.of_prefix hp⟩

/-- Each arrival contributes one pair for each key that it writes. -/
def versions (l : List (Arrival ℕ ℕ)) : List Version :=
  l.flatMap fun a => a.txn.writeKeys.dedup.filterMap fun k => (a.txn.lastWrite k).map (k, ·)

theorem length_versions (l : List (Arrival ℕ ℕ)) : (versions l).length ≤ numVersions l := by
  induction l using List.reverseRecOn with
  | nil => exact Nat.le_refl 0
  | append_singleton l a ih =>
    rw [numVersions_concat]
    simp only [versions, List.flatMap_append, List.flatMap_singleton, List.length_append]
    exact Nat.add_le_add ih (List.length_filterMap_le _ _)

/-- All known versions in the range of names, in a fixed order. -/
def names (n : ℕ) (known : Version → Bool) : List Version :=
  (((List.range n) ×ˢ (List.range n)).filter known).dedup

theorem Model.known_lt (m : Model (ofTrace l) c) (hb : Bounded n l) (hx : c.known x = true) :
    x.1 < n ∧ x.2 < n := by
  obtain ⟨a, ha, hw⟩ := writer?_ofTrace_isSome_iff.mp ((m.known x).mp hx)
  exact hb.1.of_lastWrite ha hw

theorem Model.names_length (m : Model (ofTrace l) c) (hb : Bounded n l) :
    (names n c.known).length ≤ n := by
  unfold names
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  refine le_trans (Finset.card_le_card ?_) ((List.toFinset_card_le (versions l)).trans
    ((length_versions l).trans hb.2))
  intro x hx
  have hk := (List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp hx))).2
  obtain ⟨a, ha, hw⟩ := writer?_ofTrace_isSome_iff.mp ((m.known x).mp hk)
  refine List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a, ha, List.mem_filterMap.mpr
    ⟨x.1, List.mem_dedup.mpr (Txn.writes_of_lastWrite hw), ?_⟩⟩)
  simp [hw]

/-- Version indices beyond the number of versions give unused entries of the matrices. -/
def nameAt (n : ℕ) (known : Version → Bool) (i : Fin n) : Version :=
  ((names n known)[i.val]?).getD (0, 0)

theorem Model.exists_index (m : Model (ofTrace l) c) (hb : Bounded n l) (hx : c.known x = true) :
    ∃ i, nameAt n c.known i = x := by
  have hm : x ∈ names n c.known := List.mem_dedup.mpr (List.mem_filter.mpr
    ⟨List.mem_product.mpr ⟨List.mem_range.mpr (m.known_lt hb hx).1,
      List.mem_range.mpr (m.known_lt hb hx).2⟩, hx⟩)
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
  have hin := (List.getElem?_eq_some_iff.mp hi).1.trans_le (m.names_length hb)
  exact ⟨⟨i, hin⟩, by simp [nameAt, hi]⟩

/-- Five Boolean matrices of side `n`. -/
abbrev Code (n : ℕ) := Fin n → Fin n → Bool × Bool × Bool × Bool × Bool

/-- The first two matrices use names. The last three use version indices and sessions. -/
def Core.encode (n : ℕ) (c : Core) : Code n := fun i j =>
  let x := nameAt n c.known i
  let y := nameAt n c.known j
  (c.known (i.val, j.val), c.closed (i.val, j.val), c.reach x (.sess j.val),
    c.reach x (.ver y), c.reach x (.rg y))

theorem Model.reach_known (m : Model (ofTrace l) c) (hb : Bounded n l) {q : Src}
    (hx : c.reach x q = true) :
    c.known x = true ∧ (match q with
      | .sess s => s < n
      | .ver y | .rg y => c.known y = true) := by
  obtain ⟨u, v, ht, hs, -⟩ := (m.reach x q).mp hx
  refine ⟨(m.known x).mpr ht.1.1, ?_⟩
  cases q with
  | sess s =>
    obtain ⟨a, ha, he, -⟩ := exists_arrival_of_mem_ofTrace hs.mem
    exact (he.trans hs.2) ▸ (hb.1 a ha).1
  | ver y => exact (m.known y).mpr (Option.isSome_iff_exists.mpr ⟨v, hs⟩)
  | rg y =>
    exact (m.known y).mpr (hs.2.elim (fun hw => Option.isSome_iff_exists.mpr ⟨v, hw⟩)
      fun hr => hr.1)

/-- On an accepted input in `noLateWriter` within `Bounded n`, the state contains at most
`n` versions, `n` parents and `3 * n ^ 2` pairs of ports. -/
theorem state_size (hl : noLateWriter l) (hb : Bounded n l) (hr : serChecker.run l = some c) :
    c.versions.card ≤ n ∧ c.parents.card ≤ n ∧ c.paths.card ≤ 3 * n ^ 2 := by
  have m := ((run_spec hl).2 _ hr).2
  have hv : c.versions.card ≤ n := by
    refine le_trans (Finset.card_le_card ?_)
      ((List.toFinset_card_le _).trans (m.names_length hb))
    intro x hx
    have hk : c.known x = true := decide_eq_true hx
    obtain ⟨h₁, h₂⟩ := m.known_lt hb hk
    exact List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_filter.mpr
      ⟨List.mem_product.mpr ⟨List.mem_range.mpr h₁, List.mem_range.mpr h₂⟩, hk⟩))
  have hp : c.parents ⊆ c.versions := fun _ hx =>
    of_decide_eq_true (m.closed_known (decide_eq_true hx))
  refine ⟨hv, (Finset.card_le_card hp).trans hv, ?_⟩
  let qs := (Finset.range n).image Src.sess ∪ c.versions.image Src.ver ∪ c.versions.image Src.rg
  have hq : qs.card ≤ 3 * n := by
    have h₁ : ((Finset.range n).image Src.sess).card ≤ n :=
      Finset.card_image_le.trans_eq (Finset.card_range n)
    have h₂ (f : Version → Src) : (c.versions.image f).card ≤ n :=
      Finset.card_image_le.trans hv
    have h₃ := (Finset.card_union_le _ _).trans (Nat.add_le_add h₁ (h₂ Src.ver))
    exact ((Finset.card_union_le _ _).trans (Nat.add_le_add h₃ (h₂ Src.rg))).trans (by omega)
  have hs : c.paths ⊆ c.versions ×ˢ qs := by
    rintro ⟨x, q⟩ hx
    obtain ⟨hk, hs⟩ := m.reach_known hb (x := x) (q := q) (decide_eq_true hx)
    refine Finset.mk_mem_product (of_decide_eq_true hk) ?_
    simp only [qs, Finset.mem_union]
    cases q with
    | sess s => exact .inl (.inl (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hs)))
    | ver y => exact .inl (.inr (Finset.mem_image_of_mem _ (of_decide_eq_true hs)))
    | rg y => exact .inr (Finset.mem_image_of_mem _ (of_decide_eq_true hs))
  refine (Finset.card_le_card hs).trans ?_
  rw [Finset.card_product, sq, Nat.mul_left_comm 3]
  exact Nat.mul_le_mul hv hq

theorem Model.encode_le (m : Model (ofTrace l) c) (hb : Bounded n l)
    (he : c.encode n = d.encode n) (hk : c.known = d.known) {q : Src} (hr : c.reach x q = true) :
    d.reach x q = true := by
  obtain ⟨hx, hq⟩ := m.reach_known hb hr
  obtain ⟨i, hi⟩ := m.exists_index hb hx
  have h (j : Fin n) := congrFun (congrFun he i) j
  simp only [Core.encode, ← hk, hi, Prod.mk.injEq] at h
  cases q with
  | sess s => exact (h ⟨s, hq⟩).2.2.1.symm.trans hr
  | ver y =>
    obtain ⟨j, hj⟩ := m.exists_index hb hq
    have hv := (h j).2.2.2.1
    rw [hj] at hv
    exact hv.symm.trans hr
  | rg y =>
    obtain ⟨j, hj⟩ := m.exists_index hb hq
    have hg := (h j).2.2.2.2
    rw [hj] at hg
    exact hg.symm.trans hr

/-- Equal codes give equal states for histories within the limits. -/
theorem encode_inj (m : Model (ofTrace l) c) (hb : Bounded n l)
    (m' : Model (ofTrace l') d) (hb' : Bounded n l') (he : c.encode n = d.encode n) : c = d := by
  have pair (x : Version) (h : x.1 < n ∧ x.2 < n) :
      c.known x = d.known x ∧ c.closed x = d.closed x := by
    have he' := congrFun (congrFun he ⟨x.1, h.1⟩) ⟨x.2, h.2⟩
    exact ⟨congrArg Prod.fst he', congrArg (fun z => z.2.1) he'⟩
  have hk : c.known = d.known := by
    funext x
    rw [Bool.eq_iff_iff]
    exact ⟨fun hx => (pair x (m.known_lt hb hx)).1.symm.trans hx,
      fun hx => (pair x (m'.known_lt hb' hx)).1.trans hx⟩
  refine Core.ext hk ?_ ?_
  · funext x
    rw [Bool.eq_iff_iff]
    exact ⟨fun hx => (pair x (m.known_lt hb (m.closed_known hx))).2.symm.trans hx,
      fun hx => (pair x (m'.known_lt hb' (m'.closed_known hx))).2.trans hx⟩
  · funext x q
    exact Bool.eq_iff_iff.mpr ⟨m.encode_le hb he hk, m'.encode_le hb' he.symm hk.symm⟩

theorem card_code (n : ℕ) : Fintype.card (Option (Code n)) ≤ 2 ^ (5 * n ^ 2 + 1) := by
  have hc : Fintype.card (Code n) = 2 ^ (5 * n ^ 2) := by
    rw [sq, Nat.pow_mul, Nat.pow_mul]
    simp [Code]
  rw [Fintype.card_option, hc, Nat.pow_succ 2 (5 * n ^ 2)]
  have := Nat.two_pow_pos (5 * n ^ 2)
  omega

/-- On `resolvedUpdate` within `Bounded n`, five matrices and one flag suffice. -/
theorem usesBits (n : ℕ) : serChecker.UsesBits (SmallNL n) (5 * n ^ 2 + 1) := by
  obtain ⟨e⟩ : Nonempty (Option (Code n) ↪ Fin (2 ^ (5 * n ^ 2 + 1))) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact card_code n)
  refine ⟨fun s => e (Option.map (Core.encode n) s), fun l l' h h' he => ?_⟩
  have he' := e.injective he
  cases hr : serChecker.run l <;> cases hr' : serChecker.run l' <;>
    simp only [hr, hr', Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq]
      at he' ⊢
  · rfl
  exact congrArg some (encode_inj ((run_spec h.1.1).2 _ hr).2 h.2
    ((run_spec h'.1.1).2 _ hr').2 h'.2 he')

/-- The same bound holds on `noBlindOverwrite` within `Bounded n`. -/
theorem usesBits_noBlindOverwrite (n : ℕ) : serChecker.UsesBits (Small n) (5 * n ^ 2 + 1) :=
  (usesBits n).mono fun _ h => ⟨h.1.resolvedUpdate, h.2⟩

end IsolationMonitoring.Optimal.SER
