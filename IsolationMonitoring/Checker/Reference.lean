module

public import IsolationMonitoring.Checker.Offline
public import IsolationMonitoring.Isolation.Finite
public import IsolationMonitoring.Isolation.Saturation
public import IsolationMonitoring.Foundations.FinRel
public import Mathlib.Data.List.Permutation

/-!
# Reference checkers

This file gives two offline checkers with correctness proofs. They are specifications that can
run. They are not efficient. Other checkers can be compared with them, and `decide` can use them
to prove statements about small histories.

## Main definitions

The procedures on an abstract history `H` take a list `ids` of identifiers. Their correctness
theorems assume `H.Support ids`. The list must include each transaction that writes a key and both
ends of every edge of `so ∪ wr`.

* `AbsHistory.edges H ids`: the list of the edges of `so ∪ wr`.
* `AbsHistory.inferredEdges H ids I`: the list of the inferred edges for the level `I`.
* `Level.premiseFin`, `AxiomHoldsFin`, `SatWithFin`: the premise, the axiom, and the conditions of
  `SatWith` with quantifiers over finite lists. Thus they are decidable.
* `AbsHistory.satB H ids I`: search through the permutations of `ids`. If `ids` also has no
  duplicate, the search decides satisfaction for all six levels.
* `AbsHistory.saturationB H ids I`: saturation and an acyclicity test. For RC, RA, and CC, this
  test decides satisfaction.
* `Reference.search I`, `Reference.saturation I`: the two offline checkers. They use `H.ids`.

## Main statements

* `AbsHistory.toRel_edges`, `AbsHistory.toRel_inferredEdges`: with `H.Support ids`, the two lists
  give the relations `so ∪ wr` and `inferred`.
* `AbsHistory.toRel_saturationEdges`: with `H.Support ids`, the two lists together give the
  saturated relation.
* `AbsHistory.satB_iff`, `AbsHistory.saturationB_iff`: the two procedures are correct under the
  conditions above.
* `Reference.search_decides`: the search checker decides each level.
* `Reference.saturation_decides`: the saturation checker decides each level `I ≤ cc`.
* `Reference.saturation_eq_search`: for `I ≤ cc`, the two checkers give the same verdict.
* The instance `Decidable (H ⊨ I)` for concrete histories.
* The instances for the relation `so ∪ wr`, the inferred edges, and the saturated relation of a
  concrete history.
-/

@[expose] public section

namespace IsolationMonitoring

open Relation

variable {τ κ : Type} [DecidableEq τ] [DecidableEq κ]

/-- The edges of `so ∪ wr` as a list. With `H.Support ids`, the list represents this relation. -/
def AbsHistory.edges (H : AbsHistory τ κ) [DecidableRel H.so] (ids : List τ) : FinRel τ :=
  (ids.flatMap fun a => (ids.filter fun b => H.so a b).map fun b => (a, b)) ++
    ids.flatMap fun t => (H.reads t).map fun x => (x.2, t)

/-- The premise of a level with quantifiers over the list `ids`. -/
def Level.premiseFin (I : Level) (H : AbsHistory τ κ) [DecidableRel H.so] (ids : List τ)
    (co : τ → τ → Prop) (t₂ t₃ : τ) (j : ℕ) : Prop :=
  match I with
  | .rc => ∃ i < j, ((H.reads t₃)[i]?).map Prod.snd = some t₂
  | .ra => (t₂, t₃) ∈ H.edges ids
  | .cc => TransGen (H.edges ids).toRel t₂ t₃
  | .pc => ∃ t' ∈ ids, (t₂ = t' ∨ co t₂ t') ∧ (t', t₃) ∈ H.edges ids
  | .si => (∃ t' ∈ ids, (t₂ = t' ∨ co t₂ t') ∧ (t', t₃) ∈ H.edges ids) ∨
      ∃ t' ∈ ids, (t₂ = t' ∨ co t₂ t') ∧ co t' t₃ ∧
        ∃ y ∈ H.writeKeys t', y ∈ H.writeKeys t₃
  | .ser => co t₂ t₃

instance (I : Level) (H : AbsHistory τ κ) [DecidableRel H.so] (ids : List τ)
    (co : τ → τ → Prop) [DecidableRel co] (t₂ t₃ : τ) (j : ℕ) :
    Decidable (I.premiseFin H ids co t₂ t₃ j) :=
  match I with
  | .rc => inferInstanceAs (Decidable (∃ i < j, ((H.reads t₃)[i]?).map Prod.snd = some t₂))
  | .ra => inferInstanceAs (Decidable ((t₂, t₃) ∈ H.edges ids))
  | .cc => inferInstanceAs (Decidable (TransGen (H.edges ids).toRel t₂ t₃))
  | .pc => inferInstanceAs
      (Decidable (∃ t' ∈ ids, (t₂ = t' ∨ co t₂ t') ∧ (t', t₃) ∈ H.edges ids))
  | .si => inferInstanceAs
      (Decidable ((∃ t' ∈ ids, (t₂ = t' ∨ co t₂ t') ∧ (t', t₃) ∈ H.edges ids) ∨
        ∃ t' ∈ ids, (t₂ = t' ∨ co t₂ t') ∧ co t' t₃ ∧
          ∃ y ∈ H.writeKeys t', y ∈ H.writeKeys t₃))
  | .ser => inferInstanceAs (Decidable (co t₂ t₃))

/-- The axiom of a level with quantifiers over the list `ids`. -/
def AxiomHoldsFin (I : Level) (H : AbsHistory τ κ) [DecidableRel H.so] (ids : List τ)
    (co : τ → τ → Prop) : Prop :=
  ∀ t₃ ∈ ids, ∀ r ∈ (H.reads t₃).zipIdx, ∀ t₂ ∈ ids, t₂ ≠ r.1.2 → r.1.1 ∈ H.writeKeys t₂ →
    I.premiseFin H ids co t₂ t₃ r.2 → co t₂ r.1.2

instance (I : Level) (H : AbsHistory τ κ) [DecidableRel H.so] (ids : List τ)
    (co : τ → τ → Prop) [DecidableRel co] : Decidable (AxiomHoldsFin I H ids co) :=
  inferInstanceAs (Decidable (∀ t₃ ∈ ids, ∀ r ∈ (H.reads t₃).zipIdx, ∀ t₂ ∈ ids,
    t₂ ≠ r.1.2 → r.1.1 ∈ H.writeKeys t₂ → I.premiseFin H ids co t₂ t₃ r.2 → co t₂ r.1.2))

/-- The position order of `p` contains the listed edges and satisfies the finite axiom for `I`. -/
def SatWithFin (I : Level) (H : AbsHistory τ κ) [DecidableRel H.so] (ids p : List τ) : Prop :=
  (∀ e ∈ H.edges ids, ltOf p e.1 e.2) ∧ AxiomHoldsFin I H ids (ltOf p)

instance (I : Level) (H : AbsHistory τ κ) [DecidableRel H.so] (ids p : List τ) :
    Decidable (SatWithFin I H ids p) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Search through the permutations of `ids` for an order that satisfies `SatWithFin`. With
`H.Support ids` and `ids.Nodup`, the search decides satisfaction. -/
def AbsHistory.satB (H : AbsHistory τ κ) [DecidableRel H.so] (ids : List τ) (I : Level) : Bool :=
  ids.permutations'.any fun p => decide (SatWithFin I H ids p)

instance : IsTrans τ (fun _ _ : τ => False) := ⟨fun _ _ _ h _ => h⟩

/-- The inferred edges of a level as a list. With `H.Support ids`, the list represents the inferred
relation for `I`. The premise takes the empty relation as its order argument. -/
def AbsHistory.inferredEdges (H : AbsHistory τ κ) [DecidableRel H.so] (ids : List τ)
    (I : Level) : FinRel τ :=
  ids.flatMap fun t₃ => (H.reads t₃).zipIdx.flatMap fun r =>
    (ids.filter fun t₂ => t₂ ≠ r.1.2 ∧ r.1.1 ∈ H.writeKeys t₂ ∧
      I.premiseFin H ids (fun _ _ => False) t₂ t₃ r.2).map fun t₂ => (t₂, r.1.2)

/-- Saturation and an acyclicity test. With `H.Support ids`, the test decides satisfaction at RC,
RA, and CC. -/
def AbsHistory.saturationB (H : AbsHistory τ κ) [DecidableRel H.so] (ids : List τ)
    (I : Level) : Bool :=
  (H.edges ids ++ H.inferredEdges ids I).acyclicB

variable {H : AbsHistory τ κ} [DecidableRel H.so] {ids p : List τ} {co : τ → τ → Prop}
  {t₂ t₃ : τ} {j : ℕ} {I : Level}

omit [DecidableEq τ] [DecidableEq κ] in
theorem AbsHistory.toRel_edges (hS : H.Support ids) : (H.edges ids).toRel = H.rel := by
  funext a b
  apply propext
  simp only [FinRel.toRel, edges, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro (⟨a', -, b', ⟨-, hso⟩, rfl, rfl⟩ | ⟨t, -, x, hx, rfl, rfl⟩)
    · exact Or.inl hso
    · exact Or.inr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · rintro (hso | hwr)
    · exact Or.inl ⟨a, hS.so_left hso, b, ⟨hS.so_right hso, hso⟩, rfl, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hwr
      exact Or.inr ⟨b, hS.reader hx, x, hx, rfl, rfl⟩

omit [DecidableEq τ] [DecidableEq κ] in
theorem AbsHistory.mem_edges (hS : H.Support ids) (a b : τ) :
    (a, b) ∈ H.edges ids ↔ H.rel a b :=
  iff_of_eq (congrFun (congrFun (toRel_edges hS) a) b)

omit [DecidableEq τ] in
theorem reflTransGen_iff_eq_or [IsTrans τ co] {a b : τ} :
    ReflTransGen co a b ↔ a = b ∨ co a b := by
  rw [reflTransGen_iff_eq_or_transGen, transGen_eq_self, eq_comm]

omit [DecidableEq τ] [DecidableEq κ] in
/-- For a transitive relation `co` and `H.Support ids`, the premise with finite quantifiers is
equivalent to the premise of the level. -/
theorem Level.premiseFin_iff [IsTrans τ co] (hS : H.Support ids) :
    I.premiseFin H ids co t₂ t₃ j ↔ I.premise H co t₂ t₃ j := by
  have hpc : (∃ t' ∈ ids, (t₂ = t' ∨ co t₂ t') ∧ (t', t₃) ∈ H.edges ids) ↔
      Premise.pc H co t₂ t₃ j := by
    constructor
    · rintro ⟨t', -, h₁, h₂⟩
      exact ⟨t', reflTransGen_iff_eq_or.mpr h₁, (AbsHistory.mem_edges hS _ _).mp h₂⟩
    · rintro ⟨t', h₁, h₂⟩
      exact ⟨t', hS.rel_left h₂, reflTransGen_iff_eq_or.mp h₁,
        (AbsHistory.mem_edges hS _ _).mpr h₂⟩
  cases I with
  | rc => exact Iff.rfl
  | ra => exact AbsHistory.mem_edges hS _ _
  | cc =>
    change TransGen (H.edges ids).toRel t₂ t₃ ↔ TransGen H.rel t₂ t₃
    rw [AbsHistory.toRel_edges hS]
  | pc => exact hpc
  | si =>
    refine or_congr hpc ?_
    constructor
    · rintro ⟨t', -, h₁, h₂, y, hy, hy'⟩
      exact ⟨t', y, reflTransGen_iff_eq_or.mpr h₁, h₂, hy, hy'⟩
    · rintro ⟨t', y, h₁, h₂, hy, hy'⟩
      exact ⟨t', hS.writes hy, reflTransGen_iff_eq_or.mp h₁, h₂, y, hy, hy'⟩
  | ser => exact Iff.rfl

omit [DecidableEq τ] [DecidableEq κ] in
theorem axiomHoldsFin_iff [IsTrans τ co] (hS : H.Support ids) :
    AxiomHoldsFin I H ids co ↔ AxiomHolds H co I.premise := by
  constructor
  · intro h t₃ j k t₁ t₂ hr hne hw hp
    exact h t₃ (hS.reader (List.mem_of_getElem? hr)) ((k, t₁), j)
      (List.mem_zipIdx_iff_getElem?.mpr hr) t₂ (hS.writes hw) hne hw
      ((Level.premiseFin_iff hS).mpr hp)
  · intro h t₃ _ r hr t₂ _ hne hw hp
    exact h t₃ r.2 r.1.1 r.1.2 t₂ (List.mem_zipIdx_iff_getElem?.mp hr) hne hw
      ((Level.premiseFin_iff hS).mp hp)

omit [DecidableEq κ] in
theorem satWithFin_iff (hS : H.Support ids) :
    SatWithFin I H ids p ↔ SatWith I H (ltOf p) := by
  unfold SatWithFin SatWith
  refine and_congr ?_ (axiomHoldsFin_iff hS)
  rw [← AbsHistory.toRel_edges hS]
  constructor
  · intro h a b hab
    exact h (a, b) hab
  · intro h e he
    exact h e.1 e.2 he

/-- With `H.Support ids` and `ids.Nodup`, the search through the permutations of `ids` decides
satisfaction. -/
theorem AbsHistory.satB_iff (hS : H.Support ids) (hnd : ids.Nodup) :
    H.satB ids I = true ↔ H.Sat I := by
  rw [AbsHistory.sat_iff_exists_perm hS hnd, AbsHistory.satB, List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hd⟩
    exact ⟨p, List.mem_permutations'.mp hp, (satWithFin_iff hS).mp (of_decide_eq_true hd)⟩
  · rintro ⟨p, hp, hs⟩
    exact ⟨p, List.mem_permutations'.mpr hp, decide_eq_true ((satWithFin_iff hS).mpr hs)⟩

theorem AbsHistory.toRel_inferredEdges (hS : H.Support ids) :
    (H.inferredEdges ids I).toRel = H.inferred I.premise := by
  funext t₂ t₁
  apply propext
  simp only [FinRel.toRel, inferredEdges, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨t₃, -, r, hr, t₂', ⟨-, hne, hw, hp⟩, rfl, rfl⟩
    exact ⟨t₃, r.2, r.1.1, List.mem_zipIdx_iff_getElem?.mp hr, hne, hw,
      (Level.premiseFin_iff hS).mp hp⟩
  · rintro ⟨t₃, j, k, hr, hne, hw, hp⟩
    exact ⟨t₃, hS.reader (List.mem_of_getElem? hr), ((k, t₁), j),
      List.mem_zipIdx_iff_getElem?.mpr hr, t₂,
      ⟨hS.writes hw, hne, hw, (Level.premiseFin_iff hS).mpr hp⟩, rfl, rfl⟩

/-- The two edge lists give the saturated relation on a supported abstract history. -/
theorem AbsHistory.toRel_saturationEdges (hS : H.Support ids) (I : Level) :
    (H.edges ids ++ H.inferredEdges ids I).toRel = H.saturation I := by
  rw [FinRel.toRel_append, toRel_edges hS, toRel_inferredEdges hS]
  rfl

/-- With `H.Support ids`, saturation with an acyclicity test decides satisfaction at RC, RA, and
CC. -/
theorem AbsHistory.saturationB_iff (hS : H.Support ids) (h : I ≤ .cc) :
    H.saturationB ids I = true ↔ H.Sat I := by
  rw [saturationB, FinRel.acyclicB_iff, toRel_saturationEdges hS, AbsHistory.sat_iff_acyclic h]

namespace History

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν]

instance (H : History κ ν) : DecidableRel H.toAbs.so := inferInstanceAs (DecidableRel H.so)

/-- The relation `so ∪ wr` of a concrete history is decidable. -/
instance (H : History κ ν) : DecidableRel H.toAbs.rel :=
  fun u v => decidable_of_iff ((u, v) ∈ H.toAbs.edges H.ids)
    (AbsHistory.mem_edges (toAbs_support H) u v)

/-- The inferred edges of a concrete history are decidable. -/
instance (H : History κ ν) (I : Level) : DecidableRel (H.toAbs.inferred I.premise) :=
  fun u v => decidable_of_iff ((u, v) ∈ H.toAbs.inferredEdges H.ids I)
    (iff_of_eq (congrFun (congrFun (AbsHistory.toRel_inferredEdges (toAbs_support H)) u) v))

/-- The saturated relation of a concrete history is decidable. -/
instance (H : History κ ν) (I : Level) : DecidableRel (H.toAbs.saturation I) :=
  fun u v => inferInstanceAs (Decidable (H.toAbs.rel u v ∨ H.toAbs.inferred I.premise u v))

/-- `H ⊨ I` is decidable. The procedure is the search through all permutations. -/
instance (H : History κ ν) (I : Level) : Decidable (H ⊨ I) :=
  decidable_of_iff (H.toAbs.satB H.ids I = true)
    (AbsHistory.satB_iff (toAbs_support H) (nodup_ids H))

instance (H : History κ ν) (I : Level) : Decidable (H.Consistent I) :=
  inferInstanceAs (Decidable (_ ∧ _))

end History

namespace Reference

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {I : Level}

/-- The search checker: try all permutations of the transactions as commit orders. -/
def search (I : Level) : OfflineChecker κ ν := fun H => H.toAbs.satB H.ids I

/-- The saturation checker for `rc`, `ra`, and `cc`: saturation and an acyclicity test. -/
def saturation (I : Level) : OfflineChecker κ ν := fun H => H.toAbs.saturationB H.ids I

/-- The search checker decides each level. -/
theorem search_decides (I : Level) : (search I : OfflineChecker κ ν).Decides I fun _ => True :=
  fun H _ => AbsHistory.satB_iff (History.toAbs_support H) (History.nodup_ids H)

/-- The saturation checker decides each level `I ≤ cc`. -/
theorem saturation_decides (h : I ≤ .cc) :
    (saturation I : OfflineChecker κ ν).Decides I fun _ => True :=
  fun H _ => AbsHistory.saturationB_iff (History.toAbs_support H) h

/-- For the weak levels, the two reference checkers give the same verdict. -/
theorem saturation_eq_search (h : I ≤ .cc) (H : History κ ν) : saturation I H = search I H := by
  rw [Bool.eq_iff_iff]
  exact (saturation_decides h H trivial).trans (search_decides I H trivial).symm

end Reference

end IsolationMonitoring
