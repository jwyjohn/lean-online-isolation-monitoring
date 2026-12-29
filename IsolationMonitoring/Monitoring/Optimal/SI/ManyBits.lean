module

public import IsolationMonitoring.Monitoring.Optimal.Basic
public import IsolationMonitoring.Monitoring.Optimal.LowerBound
public import IsolationMonitoring.Monitoring.Optimal.SI.ManyCorrect
public import IsolationMonitoring.Monitoring.Optimal.Size
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.ProdSigma
public import Mathlib.Tactic.Linarith

/-!
# A finite code for the SI checker

`limits_run` bounds the names and the number of versions in the state.
`state_size` bounds the number of versions and paths on accepted inputs in `Bounded n`.
`Core.encode` uses four Boolean matrices. By `usesBits_bounded`, a code of
`4 * n ^ 2 + 1` bits suffices on `Bounded n` for any number of arrivals.

`tightBits` uses the promise `resolvedUpdate`. `tightBits_noBlindOverwrite` uses
`noBlindOverwrite`. Each lower bound applies to every online checker that monitors
SI on the entire promise. Both bounds measure states on inputs that also meet
`Bounded n`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SI.Many

open History

/-- A column refers to a session below the limit or to a known version. -/
def Port.Valid (n : ℕ) (vs : Finset Version) : Port → Prop
  | .session s => s < n
  | .writer x | .group x => x ∈ vs

/-- All entries of the state use the given ranges of names and versions. -/
structure Limits (n k : ℕ) (c : Core) : Prop where
  count : c.known.card ≤ k
  names : ∀ x ∈ c.known, x.1 < n ∧ x.2 < n
  paths : ∀ x q, (x, q) ∈ c.paths → x ∈ c.known ∧ q.Valid n c.known

variable {n k : ℕ} {l : List (Arrival ℕ ℕ)} {a : Arrival ℕ ℕ} {c d : Core}
  {x : Version} {q : Port}

theorem Port.Valid.mono {vs ws : Finset Version} (h : q.Valid n vs) (hs : vs ⊆ ws) :
    q.Valid n ws := by
  cases q with
  | session => exact h
  | writer | group => exact hs h

theorem Limits.row (h : Limits n k c) {qs : Finset Port} (hx : x ∈ c.rows qs) :
    x ∈ c.known := by
  obtain ⟨⟨t, p⟩, ht, rfl⟩ := Finset.mem_image.mp hx
  exact (h.paths t p (Finset.mem_filter.mp ht).1).1

theorem Limits.column (h : Limits n k c) {xs : Finset Version} (hq : q ∈ c.columns xs) :
    q.Valid n c.known := by
  obtain ⟨⟨t, p⟩, ht, rfl⟩ := Finset.mem_image.mp hq
  exact (h.paths t p (Finset.mem_filter.mp ht).1).2

/-- An arrival adds at most one version for each key it writes. -/
theorem Limits.add (h : Limits n k c) (ha : a.sid < n)
    (hw : ∀ x ∈ lastWrites a.txn, x.1 < n ∧ x.2 < n) :
    Limits n (k + a.txn.writeKeys.dedup.length) (c.add (c.event a)) where
  count := by
    have hb : (lastWrites a.txn).card ≤ a.txn.writeKeys.dedup.length :=
      (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h.count hb)
  names t ht := (Finset.mem_union.mp ht).elim (h.names t) (hw t)
  paths t p hp := by
    have old : c.known ⊆ (c.add (c.event a)).known := Finset.subset_union_left
    have new : (c.event a).writes ⊆ (c.add (c.event a)).known := Finset.subset_union_right
    have read : (c.event a).reads ⊆ c.known := fun _ hx => (Finset.mem_inter.mp hx).2
    simp only [Core.add, Finset.mem_filter, Finset.mem_union, Finset.mem_product] at hp
    rcases hp.1 with (ho | ⟨ht, hq | hg⟩) | ⟨ht, hj⟩
    · exact ⟨old (h.paths t p ho).1, (h.paths t p ho).2.mono old⟩
    · exact ⟨old (h.row ht), (h.column hq).mono old⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hg
      exact ⟨old (h.row ht), old (read hv)⟩
    · refine ⟨old (ht.elim (fun hu => read (Finset.mem_filter.mp hu).1) h.row), ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ha
      rcases Finset.mem_union.mp hj with hj | hj <;>
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj <;> exact new hv

/-- The state limits hold even when only the names of the input have a limit. -/
theorem limits_run (hn : NamesBelow n n n l) (hr : siChecker.run l = some c) :
    Limits n (numVersions l) c := by
  induction l using List.reverseRecOn generalizing c with
  | nil =>
    obtain rfl : Core.empty = c := Option.some.inj hr
    exact ⟨le_rfl, fun _ h => (by cases h), fun _ _ h => by cases h⟩
  | append_singleton l a ih =>
    rw [OnlineChecker.run_concat] at hr
    cases hp : siChecker.run l with
    | none => rw [hp] at hr; cases hr
    | some d =>
      rw [hp] at hr
      change d.step a = some c at hr
      simp only [Core.step] at hr
      split at hr
      · cases hr
      obtain rfl := Option.some.inj hr
      rw [numVersions_concat]
      obtain ⟨hl, ha, -⟩ := namesBelow_concat.mp hn
      exact (ih hl hp).add ha fun x hx => hn.of_lastWrite (by simp) (mem_lastWrites.mp hx)

theorem limits_bounded (hb : Bounded n l) (hr : siChecker.run l = some c) : Limits n n c :=
  let h := limits_run hb.1 hr
  ⟨h.count.trans hb.2, h.names, h.paths⟩

/-- On an accepted input in `Bounded n`, the state contains at most `n` known versions
and `3 * n ^ 2` path entries. -/
theorem state_size (hb : Bounded n l) (hr : siChecker.run l = some c) :
    c.known.card ≤ n ∧ c.paths.card ≤ 3 * n ^ 2 := by
  have h := limits_bounded hb hr
  let ports := (Finset.range n).image Port.session ∪ c.known.image Port.writer ∪
    c.known.image Port.group
  have hp : ports.card ≤ 3 * n := by
    have hs : ((Finset.range n).image Port.session).card ≤ n :=
      Finset.card_image_le.trans_eq (Finset.card_range n)
    have hv (f : Version → Port) : (c.known.image f).card ≤ n :=
      Finset.card_image_le.trans h.count
    have hw := (Finset.card_union_le _ _).trans (Nat.add_le_add hs (hv Port.writer))
    exact ((Finset.card_union_le _ _).trans (Nat.add_le_add hw (hv Port.group))).trans (by omega)
  have sub : c.paths ⊆ c.known ×ˢ ports := by
    rintro ⟨x, q⟩ hx
    obtain ⟨hk, hq⟩ := h.paths x q hx
    refine Finset.mk_mem_product hk ?_
    simp only [ports, Finset.mem_union]
    cases q with
    | session s => exact .inl (.inl (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hq)))
    | writer y => exact .inl (.inr (Finset.mem_image_of_mem _ hq))
    | group y => exact .inr (Finset.mem_image_of_mem _ hq)
  refine ⟨h.count, (Finset.card_le_card sub).trans ?_⟩
  rw [Finset.card_product, sq, Nat.mul_left_comm 3]
  exact Nat.mul_le_mul h.count hp

/-- List the known versions in the range in order of key and then value. -/
def versionList (n : ℕ) (vs : Finset Version) : List Version :=
  (((List.range n) ×ˢ (List.range n)).filter fun t => decide (t ∈ vs)).dedup

/-- Use the pair `(n, n)` outside the range for unused indices. -/
def nameAt (n : ℕ) (vs : Finset Version) (i : Fin n) : Version :=
  ((versionList n vs)[i.val]?).getD (n, n)

theorem Limits.index (h : Limits n n c) (hx : x ∈ c.known) :
    ∃ i, nameAt n c.known i = x := by
  have len : (versionList n c.known).length ≤ n := by
    unfold versionList
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
    refine (Finset.card_le_card ?_).trans h.count
    intro t ht
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp ht))).2
  have hm : x ∈ versionList n c.known := by
    obtain ⟨hk, hv⟩ := h.names x hx
    exact List.mem_dedup.mpr (List.mem_filter.mpr
      ⟨List.mem_product.mpr ⟨List.mem_range.mpr hk, List.mem_range.mpr hv⟩, decide_eq_true hx⟩)
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
  exact ⟨⟨i, (List.getElem?_eq_some_iff.mp hi).1.trans_le len⟩, by simp [nameAt, hi]⟩

/-- Four Boolean matrices with `n` rows and `n` columns. -/
abbrev Code (n : ℕ) := Fin n → Fin n → Bool × Bool × Bool × Bool

/-- The first matrix gives the version names. The other three give the paths
to sessions, writers and groups in the order of those versions. -/
def Core.encode (n : ℕ) (c : Core) : Code n := fun i j =>
  let x := nameAt n c.known i
  let y := nameAt n c.known j
  (decide ((i.val, j.val) ∈ c.known), decide ((x, .session j.val) ∈ c.paths),
    decide ((x, .writer y) ∈ c.paths), decide ((x, .group y) ∈ c.paths))

theorem Limits.known_subset (h : Limits n n c) (he : c.encode n = d.encode n) :
    c.known ⊆ d.known := by
  intro x hx
  obtain ⟨hk, hv⟩ := h.names x hx
  have e := congrArg Prod.fst (congrFun (congrFun he ⟨x.1, hk⟩) ⟨x.2, hv⟩)
  exact of_decide_eq_true (e.symm.trans (decide_eq_true hx))

theorem Limits.paths_subset (h : Limits n n c) (he : c.encode n = d.encode n)
    (hk : c.known = d.known) : c.paths ⊆ d.paths := by
  rintro ⟨t, p⟩ hp
  obtain ⟨ht, hq⟩ := h.paths t p hp
  obtain ⟨i, hi⟩ := h.index ht
  have e (j : Fin n) := congrFun (congrFun he i) j
  simp only [Core.encode, ← hk, hi, Prod.mk.injEq] at e
  apply of_decide_eq_true
  cases p with
  | session s => exact (e ⟨s, hq⟩).2.1.symm.trans (decide_eq_true hp)
  | writer y =>
    obtain ⟨j, hj⟩ := h.index hq
    have hw := (e j).2.2.1
    rw [hj] at hw
    exact hw.symm.trans (decide_eq_true hp)
  | group y =>
    obtain ⟨j, hj⟩ := h.index hq
    have hg := (e j).2.2.2
    rw [hj] at hg
    exact hg.symm.trans (decide_eq_true hp)

/-- Equal matrices determine equal states within the limits. -/
theorem encode_inj (h : Limits n n c) (h' : Limits n n d) (he : c.encode n = d.encode n) :
    c = d := by
  have hk := Finset.Subset.antisymm (h.known_subset he) (h'.known_subset he.symm)
  exact Core.ext hk
    (Finset.Subset.antisymm (h.paths_subset he hk) (h'.paths_subset he.symm hk.symm))

theorem card_code (n : ℕ) : Fintype.card (Option (Code n)) ≤ 2 ^ (4 * n ^ 2 + 1) := by
  have hc : Fintype.card (Code n) = 2 ^ (4 * n ^ 2) := by
    rw [sq, Nat.pow_mul, Nat.pow_mul]
    simp [Code]
  rw [Fintype.card_option, hc, Nat.pow_succ 2 (4 * n ^ 2)]
  have := Nat.two_pow_pos (4 * n ^ 2)
  omega

/-- Four matrices and one bit for rejection suffice on all inputs in `Bounded n`. -/
theorem usesBits_bounded (n : ℕ) : siChecker.UsesBits (Bounded n) (4 * n ^ 2 + 1) := by
  obtain ⟨e⟩ : Nonempty (Option (Code n) ↪ Fin (2 ^ (4 * n ^ 2 + 1))) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact card_code n)
  refine ⟨fun s => e (Option.map (Core.encode n) s), fun l l' h h' he => ?_⟩
  have he' := e.injective he
  cases hr : siChecker.run l <;> cases hr' : siChecker.run l' <;>
    simp only [hr, hr', Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq]
      at he' ⊢
  · rfl
  exact congrArg some (encode_inj (limits_bounded h hr) (limits_bounded h' hr') he')

theorem bits_le (n : ℕ) : 4 * n ^ 2 + 1 ≤ 20 * (n / 2) ^ 2 + 21 := by
  have hn : n ≤ 2 * (n / 2) + 1 := by omega
  generalize n / 2 = m at *
  nlinarith only [Nat.pow_le_pow_left hn 2, sq_nonneg ((m : ℤ) - 2)]

open Admissible

/-- On inputs in `resolvedUpdate` that meet `Bounded n`, a code of
`20 * (n / 2) ^ 2 + 21` bits suffices for `siChecker`. -/
theorem usesBits (n : ℕ) :
    siChecker.UsesBits (fun l => resolvedUpdate l ∧ Bounded n l) (20 * (n / 2) ^ 2 + 21) :=
  ((usesBits_bounded n).mono_bits (bits_le n)).mono fun _ h => h.2

/-- On inputs in `noBlindOverwrite` that meet `Bounded n`, a code of
`20 * (n / 2) ^ 2 + 21` bits suffices for `siChecker`. -/
theorem usesBits_noBlindOverwrite (n : ℕ) :
    siChecker.UsesBits (fun l => noBlindOverwrite l ∧ Bounded n l) (20 * (n / 2) ^ 2 + 21) :=
  ((usesBits_bounded n).mono_bits (bits_le n)).mono fun _ h => h.2

/-- On `resolvedUpdate` within `Bounded n`, the lower bound is `(n / 2) ^ 2` bits.
For `siChecker`, `20 * (n / 2) ^ 2 + 21` bits suffice. -/
theorem tightBits :
    siChecker.TightBits .si resolvedUpdate (fun n l => resolvedUpdate l ∧ Bounded n l)
      (fun n => (n / 2) ^ 2) 20 21 :=
  ⟨usesBits, LowerBound.needsBits_resolvedUpdate (by decide : Level.cc ≤ .si)⟩

/-- On `noBlindOverwrite` within `Bounded n`, the lower bound is `(n / 2) ^ 2` bits.
For `siChecker`, `20 * (n / 2) ^ 2 + 21` bits suffice. -/
theorem tightBits_noBlindOverwrite :
    siChecker.TightBits .si noBlindOverwrite (fun n l => noBlindOverwrite l ∧ Bounded n l)
      (fun n => (n / 2) ^ 2) 20 21 :=
  ⟨usesBits_noBlindOverwrite, LowerBound.needsBits_noBlindOverwrite (by decide : Level.cc ≤ .si)⟩

end IsolationMonitoring.Optimal.SI.Many
