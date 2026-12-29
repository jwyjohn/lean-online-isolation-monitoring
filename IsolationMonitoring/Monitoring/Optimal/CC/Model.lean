module

public import IsolationMonitoring.Foundations.Rel
public import IsolationMonitoring.Model.History
public import IsolationMonitoring.Monitoring.Optimal.CC.Checker

/-!
# The meaning of a state of the checker for CC with one key

This file connects a state of the checker of `Monitoring/Optimal/CC/Checker.lean` with a relation
on transaction identifiers. The statements do not use a history. The file
`Monitoring/Optimal/CC/Correct.lean` applies them to the saturated relation of a history.

## Main definitions

* `Optimal.CC.OneKey.Model wr R base mem σ`: the state `σ` describes the relation `R`. The map
  `wr` gives the writer of each version. The set `mem s` gives the transactions used for
  session `s`. It can include a read source from another session. `Model.push` requires `base ≤ R`.
* `Optimal.CC.OneKey.Link σ wr s t w`: the edge from the writer of the current version of session
  `s` to the writer `w` of the version `t`, if the two versions are different.

## Main statements

* `transGen_sup_into`: the paths of a relation with new edges into one new node.
* `transGen_eq_of_le`: two relations have the same transitive closure if each of them is in the
  transitive closure of the other relation.
* `Optimal.CC.OneKey.Model.read`: assume `Model` and acyclic `R`. Each writer gives at most one
  version. For a read with a known writer, the result is `none` exactly when adding `Link`
  gives a cycle. On success, the new state describes this relation.
* `Optimal.CC.OneKey.Model.push`: add a fresh transaction `n` after all transactions in `mem s`,
  with an optional fresh version. Under the conditions on the old and new maps and relations,
  the new state describes the relation with the edges into `n`.
-/

@[expose] public section

namespace IsolationMonitoring

open Relation

section Rel

variable {α : Type*} {r r' : α → α → Prop} {P : α → Prop} {n a b u v : α}

/--
Let each new edge go from a node with the property `P` into the node `n`. Let no edge of `r`
leave `n`, and let `n` not have the property `P`. Then a path of the new relation is a path of
`r`, or it is a path of `r` to a node with the property `P` and then one new edge.
-/
theorem transGen_sup_into (hout : ∀ c, ¬ r n c) (hP : ¬ P n) :
    TransGen (r ⊔ fun x y => P x ∧ y = n) a b ↔
      TransGen r a b ∨ ((∃ p, P p ∧ ReflTransGen r a p) ∧ b = n) := by
  constructor
  · intro h
    induction h with
    | single hab =>
      rcases hab with hab | ⟨hp, rfl⟩
      · exact Or.inl (TransGen.single hab)
      · exact Or.inr ⟨⟨_, hp, ReflTransGen.refl⟩, rfl⟩
    | tail _ hcb ih =>
      rcases ih with ih | ⟨-, rfl⟩
      · rcases hcb with hcb | ⟨hp, rfl⟩
        · exact Or.inl (ih.tail hcb)
        · exact Or.inr ⟨⟨_, hp, ih.to_reflTransGen⟩, rfl⟩
      · rcases hcb with hcb | ⟨hp, -⟩
        · exact absurd hcb (hout _)
        · exact absurd hp hP
  · rintro (h | ⟨⟨p, hp, hap⟩, rfl⟩)
    · exact TransGen.mono le_sup_left _ _ h
    · exact TransGen.tail' (ReflTransGen.mono le_sup_left _ _ hap) (Or.inr ⟨hp, rfl⟩)

/-- Two relations have the same transitive closure, if each of them is in the transitive closure
of the other relation. -/
theorem transGen_eq_of_le (h₁ : r ≤ TransGen r') (h₂ : r' ≤ TransGen r) :
    TransGen r = TransGen r' := by
  have key : ∀ {r r' : α → α → Prop}, r ≤ TransGen r' →
      ∀ a b, TransGen r a b → TransGen r' a b := by
    intro r r' h a b hab
    induction hab with
    | single hab => exact h _ _ hab
    | tail _ hcb ih => exact ih.trans (h _ _ hcb)
  funext a b
  exact propext ⟨key h₁ a b, key h₂ a b⟩

/-- Two relations with the same transitive closure have the same reflexive transitive closure. -/
theorem reflTransGen_eq_of_transGen_eq (h : TransGen r = TransGen r') :
    ReflTransGen r = ReflTransGen r' := by
  funext a b
  rw [reflTransGen_iff_eq_or_transGen, reflTransGen_iff_eq_or_transGen, h]

/-- A path with possible length zero in `r ⊔ Rel.edge u v` is such a path in `r`, or it has a part
in `r` to `u` and a part in `r` from `v`. -/
theorem reflTransGen_sup_edge (h : ReflTransGen (r ⊔ Rel.edge u v) a b) :
    ReflTransGen r a b ∨ (ReflTransGen r a u ∧ ReflTransGen r v b) := by
  rcases reflTransGen_iff_eq_or_transGen.mp h with rfl | h
  · exact Or.inl ReflTransGen.refl
  · exact (transGen_sup_edge h).imp_left TransGen.to_reflTransGen

end Rel

namespace Optimal.CC.OneKey

variable {ν : Type} [DecidableEq ν] {wr : ν → Option TxnId} {R R' base base' : TxnId → TxnId → Prop}
  {mem memF : ℕ → TxnId → Prop} {σ : Graph ν}

/--
The state `σ` describes the relation `R` on transaction identifiers. The set `mem s` can include
a read source from another session.

* A value is a version if and only if it has a writer.
* A version is below another version exactly when a nonempty path in `R` connects their writers
  in that order.
* If session `s` has no current version, no writer reaches a transaction in `mem s` through `R`.
* If `m` is current for `s`, its writer reaches a transaction in `mem s` through `base`.
  Each writer that reaches a transaction in `mem s` through `R` reaches the writer of `m`
  through `R`. All paths in these two conditions on sessions can have length zero.
-/
structure Model (wr : ν → Option TxnId) (R base : TxnId → TxnId → Prop)
    (mem : ℕ → TxnId → Prop) (σ : Graph ν) : Prop where
  /-- The versions are the values with a writer. -/
  ver : ∀ x, σ.ver x = true ↔ (wr x).isSome
  /-- The order on versions records nonempty paths in `R` between their writers. -/
  below : ∀ x y, σ.below x y = true ↔
    ∃ t u, wr x = some t ∧ wr y = some u ∧ TransGen R t u
  /-- If session `s` has no current version, no writer reaches a member of `mem s` in `R`. -/
  curNone : ∀ s, σ.cur s = none → ∀ t, mem s t → ∀ x u, wr x = some u → ¬ ReflTransGen R u t
  /-- The current writer reaches `mem s` in `base`. Each writer that reaches `mem s` in `R`
  reaches the current writer in `R`. -/
  curSome : ∀ s m, σ.cur s = some m → ∃ w, wr m = some w ∧
    (∃ t, mem s t ∧ ReflTransGen base w t) ∧
      ∀ t, mem s t → ∀ x u, wr x = some u → ReflTransGen R u t → ReflTransGen R u w

omit [DecidableEq ν] in
/-- The property `Model` depends only on the transitive closure of the relation. -/
theorem Model.congr (h : TransGen R = TransGen R') (M : Model wr R base mem σ) :
    Model wr R' base mem σ := by
  have h' := reflTransGen_eq_of_transGen_eq h
  exact ⟨M.ver, h ▸ M.below, h' ▸ M.curNone, h' ▸ M.curSome⟩

/-- The edge from the writer of the current version of session `s` to the writer `w` of the
version `t`, if the two versions are different. -/
def Link (σ : Graph ν) (wr : ν → Option TxnId) (s : ℕ) (t : ν) (w : TxnId) (x y : TxnId) : Prop :=
  y = w ∧ ∃ m, σ.cur s = some m ∧ m ≠ t ∧ wr m = some x

/--
Assume `Model wr R base mem σ` and acyclic `R`. Each writer gives at most one version.
Session `s` reads version `t` with known writer `w`. The read gives `none` exactly when
the relation with `Link` has a cycle. On success this relation is acyclic. The new state
describes it with `w` added to `mem s`.
-/
theorem Model.read (M : Model wr R base mem σ) (hR : Acyclic R)
    (hinj : ∀ x y u, wr x = some u → wr y = some u → x = y) {s : ℕ} {t : ν} {w : TxnId}
    (ht : wr t = some w) :
    (σ.read s t = none → ¬ Acyclic (R ⊔ Link σ wr s t w)) ∧
      ∀ σ₁, σ.read s t = some σ₁ → Acyclic (R ⊔ Link σ wr s t w) ∧
        Model wr (R ⊔ Link σ wr s t w) base (fun s' x => mem s' x ∨ (s' = s ∧ x = w)) σ₁ := by
  cases hcur : σ.cur s with
  | none =>
    have hL : R ⊔ Link σ wr s t w = R := by
      funext x y
      refine propext ⟨fun h => h.elim id fun ⟨_, m, hm, _⟩ => ?_, Or.inl⟩
      rw [hcur] at hm
      cases hm
    rw [hL]
    refine ⟨fun h => by simp [Graph.read, hcur] at h, fun σ₁ h => ⟨hR, ?_⟩⟩
    have e : σ₁ = { σ with cur := Function.update σ.cur s (some t) } := by
      simpa [Graph.read, hcur] using h.symm
    subst e
    refine ⟨M.ver, M.below, ?_, ?_⟩
    · intro s' hs' x' hx'
      change Function.update σ.cur s (some t) s' = none at hs'
      have hne : s' ≠ s := by
        rintro rfl
        simp at hs'
      rw [Function.update_of_ne hne] at hs'
      rcases hx' with hx' | ⟨rfl, -⟩
      · exact M.curNone s' hs' x' hx'
      · exact absurd rfl hne
    · intro s' m hs'
      change Function.update σ.cur s (some t) s' = some m at hs'
      by_cases hss : s' = s
      · subst hss
        rw [Function.update_self] at hs'
        obtain rfl : t = m := Option.some.inj hs'
        refine ⟨w, ht, ⟨w, Or.inr ⟨rfl, rfl⟩, ReflTransGen.refl⟩, ?_⟩
        rintro x' (hx' | ⟨-, rfl⟩) y u hu hux
        · exact absurd hux (M.curNone s' hcur x' hx' y u hu)
        · exact hux
      · rw [Function.update_of_ne hss] at hs'
        obtain ⟨w', hw', ⟨p, hp, hwp⟩, hmax⟩ := M.curSome s' m hs'
        refine ⟨w', hw', ⟨p, Or.inl hp, hwp⟩, ?_⟩
        rintro x' (hx' | ⟨rfl, -⟩) y u hu hux
        · exact hmax x' hx' y u hu hux
        · exact absurd rfl hss
  | some m =>
    obtain ⟨wm, hwm, ⟨p₀, hp₀, hwp₀⟩, hmax⟩ := M.curSome s m hcur
    by_cases htm : t = m
    · subst htm
      obtain rfl : wm = w := Option.some.inj (hwm.symm.trans ht)
      have hL : R ⊔ Link σ wr s t wm = R := by
        funext x y
        refine propext ⟨fun h => h.elim id fun ⟨_, m, hm, hne, _⟩ => ?_, Or.inl⟩
        rw [hcur] at hm
        exact absurd (Option.some.inj hm).symm hne
      rw [hL]
      refine ⟨fun h => by simp [Graph.read, hcur] at h, fun σ₁ h => ⟨hR, ?_⟩⟩
      have e : σ₁ = σ := by simpa [Graph.read, hcur] using h.symm
      subst e
      refine ⟨M.ver, M.below, ?_, ?_⟩
      · intro s' hs' x' hx'
        rcases hx' with hx' | ⟨rfl, -⟩
        · exact M.curNone s' hs' x' hx'
        · rw [hcur] at hs'
          cases hs'
      · intro s' m' hs'
        obtain ⟨w', hw', ⟨p, hp, hwp⟩, hmax'⟩ := M.curSome s' m' hs'
        refine ⟨w', hw', ⟨p, Or.inl hp, hwp⟩, ?_⟩
        rintro x' (hx' | ⟨rfl, rfl⟩) y u hu hux
        · exact hmax' x' hx' y u hu hux
        · rw [hcur] at hs'
          obtain rfl : t = m' := Option.some.inj hs'
          obtain rfl : w' = x' := Option.some.inj (hw'.symm.trans ht)
          exact hux
    · have hne : wm ≠ w := fun e => htm (hinj t m w ht (e ▸ hwm))
      have hL : R ⊔ Link σ wr s t w = R ⊔ Rel.edge wm w := by
        funext x y
        refine propext (or_congr Iff.rfl ⟨?_, ?_⟩)
        · rintro ⟨rfl, m', hm', -, hx⟩
          rw [hcur] at hm'
          obtain rfl : m = m' := Option.some.inj hm'
          exact ⟨Option.some.inj (hx.symm.trans hwm), rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨rfl, m, hcur, fun e => htm e.symm, hwm⟩
      rw [hL]
      have hbelow : σ.below t m = true ↔ ReflTransGen R w wm := by
        rw [M.below, reflTransGen_iff_eq_or_transGen]
        constructor
        · rintro ⟨t', u', ht', hu', h⟩
          rw [ht] at ht'
          rw [hwm] at hu'
          cases ht'
          cases hu'
          exact Or.inr h
        · rintro (e | h)
          · exact absurd e hne
          · exact ⟨w, wm, ht, hwm, h⟩
      by_cases hb : σ.below t m = true
      · exact ⟨fun _ => not_acyclic_sup_edge (hbelow.mp hb),
          fun σ₁ h => by simp [Graph.read, hcur, htm, hb] at h⟩
      · have hacyc : Acyclic (R ⊔ Rel.edge wm w) :=
          Acyclic.sup_edge hR fun h => hb (hbelow.mpr h)
        refine ⟨fun h => by simp [Graph.read, hcur, htm, hb] at h, fun σ₁ h => ⟨hacyc, ?_⟩⟩
        have e : σ₁ =
            { ver := σ.ver
              below := fun x y => σ.below x y ||
                ((decide (x = m) || σ.below x m) && (decide (y = t) || σ.below t y))
              cur := Function.update σ.cur s (some t) } := by
          simpa [Graph.read, hcur, htm, hb] using h.symm
        subst e
        have hA : ∀ x, (x = m ∨ σ.below x m = true) ↔
            ∃ t', wr x = some t' ∧ ReflTransGen R t' wm := by
          intro x
          constructor
          · rintro (rfl | h)
            · exact ⟨wm, hwm, ReflTransGen.refl⟩
            · obtain ⟨t', u', ht', hu', h⟩ := (M.below x m).mp h
              rw [hwm] at hu'
              cases hu'
              exact ⟨t', ht', h.to_reflTransGen⟩
          · rintro ⟨t', ht', h⟩
            rcases reflTransGen_iff_eq_or_transGen.mp h with e | h
            · exact Or.inl (hinj x m t' ht' (e ▸ hwm))
            · exact Or.inr ((M.below x m).mpr ⟨t', wm, ht', hwm, h⟩)
        have hB : ∀ y, (y = t ∨ σ.below t y = true) ↔
            ∃ u', wr y = some u' ∧ ReflTransGen R w u' := by
          intro y
          constructor
          · rintro (rfl | h)
            · exact ⟨w, ht, ReflTransGen.refl⟩
            · obtain ⟨t', u', ht', hu', h⟩ := (M.below t y).mp h
              rw [ht] at ht'
              cases ht'
              exact ⟨u', hu', h.to_reflTransGen⟩
          · rintro ⟨u', hu', h⟩
            rcases reflTransGen_iff_eq_or_transGen.mp h with e | h
            · exact Or.inl (hinj y t u' hu' (e ▸ ht))
            · exact Or.inr ((M.below t y).mpr ⟨w, u', ht, hu', h⟩)
        have hmono : ∀ {a b}, ReflTransGen R a b → ReflTransGen (R ⊔ Rel.edge wm w) a b :=
          fun h => ReflTransGen.mono le_sup_left _ _ h
        have hedge : (R ⊔ Rel.edge wm w) wm w := Or.inr ⟨rfl, rfl⟩
        refine ⟨M.ver, ?_, ?_, ?_⟩
        · intro x y
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro (h | ⟨hx, hy⟩)
            · obtain ⟨t', u', ht', hu', h⟩ := (M.below x y).mp h
              exact ⟨t', u', ht', hu', TransGen.mono le_sup_left _ _ h⟩
            · obtain ⟨t', ht', h₁⟩ := (hA x).mp hx
              obtain ⟨u', hu', h₂⟩ := (hB y).mp hy
              exact ⟨t', u', ht', hu', (TransGen.tail' (hmono h₁) hedge).trans_left (hmono h₂)⟩
          · rintro ⟨t', u', ht', hu', h⟩
            rcases transGen_sup_edge h with h | ⟨h₁, h₂⟩
            · exact Or.inl ((M.below x y).mpr ⟨t', u', ht', hu', h⟩)
            · exact Or.inr ⟨(hA x).mpr ⟨t', ht', h₁⟩, (hB y).mpr ⟨u', hu', h₂⟩⟩
        · intro s' hs' x' hx' y u hu hux
          change Function.update σ.cur s (some t) s' = none at hs'
          have hss : s' ≠ s := by
            rintro rfl
            simp at hs'
          rw [Function.update_of_ne hss] at hs'
          have hx'' : mem s' x' := hx'.resolve_right fun h => hss h.1
          rcases reflTransGen_sup_edge hux with h | ⟨-, h⟩
          · exact M.curNone s' hs' x' hx'' y u hu h
          · exact M.curNone s' hs' x' hx'' t w ht h
        · intro s' m' hs'
          change Function.update σ.cur s (some t) s' = some m' at hs'
          by_cases hss : s' = s
          · subst hss
            rw [Function.update_self] at hs'
            obtain rfl : t = m' := Option.some.inj hs'
            refine ⟨w, ht, ⟨w, Or.inr ⟨rfl, rfl⟩, ReflTransGen.refl⟩, ?_⟩
            rintro x' (hx' | ⟨-, rfl⟩) y u hu hux
            · have key : ReflTransGen R u wm := by
                rcases reflTransGen_sup_edge hux with h | ⟨h, -⟩
                · exact hmax x' hx' y u hu h
                · exact h
              exact (hmono key).tail hedge
            · exact hux
          · rw [Function.update_of_ne hss] at hs'
            obtain ⟨w', hw', ⟨p, hp, hwp⟩, hmax'⟩ := M.curSome s' m' hs'
            refine ⟨w', hw', ⟨p, Or.inl hp, hwp⟩, ?_⟩
            intro x' hx' y u hu hux
            have hx'' : mem s' x' := hx'.resolve_right fun h => hss h.1
            rcases reflTransGen_sup_edge hux with h | ⟨h₁, h₂⟩
            · exact hmono (hmax' x' hx'' y u hu h)
            · exact ((hmono h₁).tail hedge).trans (hmono (hmax' x' hx'' t w ht h₂))

/--
Assume `Model wr R base mem σ` and `base ≤ R`. Each writer gives at most one version.
Let `n` have no incident edge in `R`, no entry in `mem` and no version in `wr`.
Add edges from each member of `mem s` to `n`. Let `base'` contain `base` and these edges.
The new map `wr'` assigns an optional fresh version to `n` and preserves the old writers.
The sets `memF` agree with `mem` outside session `s`. For `s`, keep any subset of `mem s`
and add `n`. Then the new state describes the extended relation.
-/
theorem Model.push (M : Model wr R base mem σ)
    (hinj : ∀ x y u, wr x = some u → wr y = some u → x = y) {n : TxnId} {s : ℕ} (o : Option ν)
    (hbR : base ≤ R) (hn : ∀ x, ¬ R n x) (hn' : ∀ x, ¬ R x n) (hmem : ∀ s', ¬ mem s' n)
    (hwr : ∀ x u, wr x = some u → u ≠ n) (hc : ∀ c, o = some c → wr c = none)
    (hbase : base ≤ base') (hpar : ∀ p, mem s p → base' p n)
    (hF : ∀ s' t, memF s' t → (t = n ∧ s' = s) ∨ mem s' t)
    (hF' : ∀ s' t, s' ≠ s → mem s' t → memF s' t) (hFn : memF s n)
    {wr' : ν → Option TxnId} (hwr' : ∀ x, wr' x = if o = some x then some n else wr x) :
    Model wr' (R ⊔ fun x y => mem s x ∧ y = n) base' memF (σ.writeOpt s o) := by
  have hTG : ∀ a b, TransGen (R ⊔ fun x y => mem s x ∧ y = n) a b ↔
      TransGen R a b ∨ ((∃ p, mem s p ∧ ReflTransGen R a p) ∧ b = n) :=
    fun a b => transGen_sup_into hn (hmem s)
  have hRn : ∀ a, ¬ TransGen R a n := fun a h => by
    obtain ⟨c, -, hc'⟩ := TransGen.tail'_iff.mp h
    exact hn' c hc'
  have hRn' : ∀ a, ¬ TransGen R n a := fun a h => by
    obtain ⟨c, hc', -⟩ := TransGen.head'_iff.mp h
    exact hn c hc'
  -- paths to an old transaction
  have hold : ∀ a b, b ≠ n → (ReflTransGen (R ⊔ fun x y => mem s x ∧ y = n) a b ↔
      ReflTransGen R a b) := by
    intro a b hb
    rw [reflTransGen_iff_eq_or_transGen, reflTransGen_iff_eq_or_transGen, hTG]
    simp [hb]
  -- paths to the new transaction
  have hnew : ∀ a, a ≠ n → (ReflTransGen (R ⊔ fun x y => mem s x ∧ y = n) a n ↔
      ∃ p, mem s p ∧ ReflTransGen R a p) := by
    intro a ha
    rw [reflTransGen_iff_eq_or_transGen, hTG]
    simp [hRn a, Ne.symm ha]
  -- no path leaves the new transaction
  have hout : ∀ b, ReflTransGen (R ⊔ fun x y => mem s x ∧ y = n) n b → b = n := by
    intro b h
    rcases reflTransGen_iff_eq_or_transGen.mp h with e | h
    · exact e
    · rcases (hTG n b).mp h with h | ⟨⟨p, hp, hnp⟩, -⟩
      · exact absurd h (hRn' b)
      · rcases reflTransGen_iff_eq_or_transGen.mp hnp with e | h
        · exact absurd (e ▸ hp) (hmem s)
        · exact absurd h (hRn' p)
  have hmono : ∀ {a b}, ReflTransGen R a b →
      ReflTransGen (R ⊔ fun x y => mem s x ∧ y = n) a b :=
    fun h => ReflTransGen.mono le_sup_left _ _ h
  have hmemne : ∀ {s' t}, mem s' t → t ≠ n := fun h e => hmem _ (e ▸ h)
  cases o with
  | none =>
    have e : wr' = wr := by
      funext x
      simp [hwr']
    subst e
    change Model wr' _ base' memF σ
    refine ⟨M.ver, ?_, ?_, ?_⟩
    · intro x y
      rw [M.below]
      refine exists_congr fun t => exists_congr fun u => and_congr_right fun _ =>
        and_congr_right fun hu => ?_
      rw [hTG]
      simp [hwr y u hu]
    · intro s' hs' t ht x u hu hut
      rcases hF s' t ht with ⟨rfl, rfl⟩ | ht'
      · obtain ⟨p, hp, hup⟩ := (hnew u (hwr x u hu)).mp hut
        exact M.curNone s' hs' p hp x u hu hup
      · exact M.curNone s' hs' t ht' x u hu ((hold u t (hmemne ht')).mp hut)
    · intro s' m hs'
      obtain ⟨w, hw, ⟨p, hp, hwp⟩, hmax⟩ := M.curSome s' m hs'
      refine ⟨w, hw, ?_, ?_⟩
      · by_cases hss : s' = s
        · subst hss
          exact ⟨n, hFn, (ReflTransGen.mono hbase _ _ hwp).tail (hpar p hp)⟩
        · exact ⟨p, hF' s' p hss hp, ReflTransGen.mono hbase _ _ hwp⟩
      · intro t ht x u hu hut
        rcases hF s' t ht with ⟨rfl, rfl⟩ | ht'
        · obtain ⟨p', hp', hup⟩ := (hnew u (hwr x u hu)).mp hut
          exact hmono (hmax p' hp' x u hu hup)
        · exact hmono (hmax t ht' x u hu ((hold u t (hmemne ht')).mp hut))
  | some c =>
    have hc' : wr c = none := hc c rfl
    have hwc : wr' c = some n := by simp [hwr']
    have hwo : ∀ x, x ≠ c → wr' x = wr x := by
      intro x hx
      simp [hwr', Ne.symm hx]
    -- the writers after the write
    have hcases : ∀ x u, wr' x = some u → (x = c ∧ u = n) ∨ (x ≠ c ∧ wr x = some u) := by
      intro x u h
      by_cases hx : x = c
      · subst hx
        rw [hwc] at h
        exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
      · rw [hwo x hx] at h
        exact Or.inr ⟨hx, h⟩
    have hnb : ∀ y, σ.below c y = false := by
      intro y
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨t, u, ht, -⟩ := (M.below c y).mp h
      rw [hc'] at ht
      cases ht
    have hnb' : ∀ x, σ.below x c = false := by
      intro x
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨t, u, -, hu, -⟩ := (M.below x c).mp h
      rw [hc'] at hu
      cases hu
    change Model wr' _ base' memF (σ.write s c)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x = c
      · subst hx
        simp [Graph.write, hwc]
      · rw [hwo x hx, ← M.ver]
        simp [Graph.write, hx]
    · intro x y
      by_cases hy : y = c
      · subst hy
        by_cases hx : x = y
        · subst hx
          -- no version is below itself
          have h₁ : (σ.write s x).below x x = false := by
            cases hcur : σ.cur s with
            | none => simp [Graph.write, hnb, hcur]
            | some m =>
              have hm : x ≠ m := by
                rintro rfl
                obtain ⟨w, hw, -⟩ := M.curSome s x hcur
                rw [hc'] at hw
                cases hw
              simp [Graph.write, hnb, hcur, hm]
          rw [h₁]
          refine iff_of_false (by simp) ?_
          rintro ⟨t, u, ht, hu, h⟩
          rw [hwc] at ht hu
          cases ht
          cases hu
          rcases (hTG n n).mp h with h | ⟨⟨p, hp, hnp⟩, -⟩
          · exact hRn n h
          · rcases reflTransGen_iff_eq_or_transGen.mp hnp with e | h
            · exact hmem s (e ▸ hp)
            · exact hRn' p h
        · rw [hwo x hx]
          constructor
          · intro h
            have h' : ∃ m, σ.cur s = some m ∧ (x = m ∨ σ.below x m = true) := by
              cases hcur : σ.cur s with
              | none => simp [Graph.write, hnb', hcur] at h
              | some m => exact ⟨m, rfl, by simpa [Graph.write, hnb', hcur] using h⟩
            obtain ⟨m, hcur, hxm⟩ := h'
            obtain ⟨w, hw, ⟨p, hp, hwp⟩, -⟩ := M.curSome s m hcur
            have hwp' : ReflTransGen R w p := ReflTransGen.mono hbR _ _ hwp
            rcases hxm with rfl | hxm
            · exact ⟨w, n, hw, hwc, (hTG w n).mpr (Or.inr ⟨⟨p, hp, hwp'⟩, rfl⟩)⟩
            · obtain ⟨t, u, ht, hu, h⟩ := (M.below x m).mp hxm
              rw [hw] at hu
              cases hu
              exact ⟨t, n, ht, hwc,
                (hTG t n).mpr (Or.inr ⟨⟨p, hp, h.to_reflTransGen.trans hwp'⟩, rfl⟩)⟩
          · rintro ⟨t, u, ht, hu, h⟩
            rw [hwc] at hu
            cases hu
            rcases (hTG t n).mp h with h | ⟨⟨p, hp, htp⟩, -⟩
            · exact absurd h (hRn t)
            · cases hcur : σ.cur s with
              | none => exact absurd htp (M.curNone s hcur p hp x t ht)
              | some m =>
                obtain ⟨w, hw, -, hmax⟩ := M.curSome s m hcur
                have htw := hmax p hp x t ht htp
                have : x = m ∨ σ.below x m = true := by
                  rcases reflTransGen_iff_eq_or_transGen.mp htw with e | h
                  · exact Or.inl (hinj x m t ht (e ▸ hw))
                  · exact Or.inr ((M.below x m).mpr ⟨t, w, ht, hw, h⟩)
                simpa [Graph.write, hnb', hcur] using this
      · rw [hwo y hy]
        have h₁ : (σ.write s c).below x y = σ.below x y := by simp [Graph.write, hy]
        rw [h₁]
        by_cases hx : x = c
        · subst hx
          rw [hnb y]
          refine iff_of_false (by simp) ?_
          rintro ⟨t, u, ht, hu, h⟩
          rw [hwc] at ht
          cases ht
          exact hwr y u hu (hout u h.to_reflTransGen)
        · rw [hwo x hx, M.below]
          refine exists_congr fun t => exists_congr fun u => and_congr_right fun _ =>
            and_congr_right fun hu => ?_
          rw [hTG]
          simp [hwr y u hu]
    · intro s' hs' t ht x u hu hut
      change Function.update σ.cur s (some c) s' = none at hs'
      have hss : s' ≠ s := by
        rintro rfl
        simp at hs'
      rw [Function.update_of_ne hss] at hs'
      have ht' : mem s' t := (hF s' t ht).resolve_left fun h => hss h.2
      rcases hcases x u hu with ⟨-, rfl⟩ | ⟨-, hu'⟩
      · exact hmemne ht' (hout t hut)
      · exact M.curNone s' hs' t ht' x u hu' ((hold u t (hmemne ht')).mp hut)
    · intro s' m hs'
      change Function.update σ.cur s (some c) s' = some m at hs'
      by_cases hss : s' = s
      · subst hss
        rw [Function.update_self] at hs'
        obtain rfl : c = m := Option.some.inj hs'
        refine ⟨n, hwc, ⟨n, hFn, ReflTransGen.refl⟩, ?_⟩
        intro t ht x u hu hut
        rcases hF s' t ht with ⟨rfl, -⟩ | ht'
        · exact hut
        · exact hut.tail (Or.inr ⟨ht', rfl⟩)
      · rw [Function.update_of_ne hss] at hs'
        obtain ⟨w, hw, ⟨p, hp, hwp⟩, hmax⟩ := M.curSome s' m hs'
        have hm : m ≠ c := by
          rintro rfl
          rw [hc'] at hw
          cases hw
        refine ⟨w, (hwo m hm).trans hw, ⟨p, hF' s' p hss hp, ReflTransGen.mono hbase _ _ hwp⟩, ?_⟩
        intro t ht x u hu hut
        have ht' : mem s' t := (hF s' t ht).resolve_left fun h => hss h.2
        rcases hcases x u hu with ⟨-, rfl⟩ | ⟨-, hu'⟩
        · exact absurd (hout t hut) (hmemne ht')
        · exact hmono (hmax t ht' x u hu' ((hold u t (hmemne ht')).mp hut))

end Optimal.CC.OneKey

end IsolationMonitoring
