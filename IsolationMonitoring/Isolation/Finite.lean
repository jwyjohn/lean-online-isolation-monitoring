module

public import IsolationMonitoring.Isolation.Level
public import IsolationMonitoring.Foundations.ListOrder

/-!
# Finite commit orders

The definition of `AbsHistory.Sat` uses a strict total order on the full type of transaction
identifiers. A history contains a finite number of transactions. A permutation of their
identifiers is sufficient as a finite witness. The decision procedures and the database model
use this result.

## Main definitions

* `AbsHistory.Support H ids`: the list `ids` includes each transaction that writes a key and both
  ends of every edge of `so ∪ wr`.
* `SatWith I H co`: `co` contains `so ∪ wr` and satisfies the axiom of level `I`. This
  definition does not say that `co` is a strict total order.

## Main statements

* `Level.premise_mono_co`: the premise of each level is monotone in the commit order.
* `AbsHistory.sat_iff_exists_perm`: let `H.Support ids` and `ids.Nodup` hold. Then `H` satisfies
  `I` if and only if a permutation `p` of `ids` exists such that `SatWith I H (ltOf p)`.
* `History.toAbs_support`: the abstract history of a concrete history `H` has its support in
  `H.ids`.
* `History.sat_iff_exists_perm`: a concrete history `H` satisfies `I` if and only if a permutation
  `p` of `H.ids` exists such that `SatWith I H.toAbs (ltOf p)`.
* `History.mem_of_rel`, `History.mem_of_wr`, `History.mem_of_transGen_rel`: the two ends of an edge
  or a path of `so ∪ wr` are in the history.
* `History.reflTransGen_rel_mem`: an ancestor of a transaction of the history is in the history.
* `History.idx_le_of_reflTransGen`: if `so ∪ wr` is acyclic, an ancestor in the same session does
  not have a larger index.
-/

@[expose] public section

namespace IsolationMonitoring

open Relation

variable {τ κ : Type*} {H : AbsHistory τ κ} {ids : List τ} {co co' : τ → τ → Prop}
  {t₂ t₃ a b : τ} {j : ℕ} {I : Level}

/-- The list `ids` includes each transaction that writes a key and both ends of every edge of
`so ∪ wr`. -/
structure AbsHistory.Support (H : AbsHistory τ κ) (ids : List τ) : Prop where
  /-- The source of a session order edge is in `ids`. -/
  so_left : ∀ {a b}, H.so a b → a ∈ ids
  /-- The target of a session order edge is in `ids`. -/
  so_right : ∀ {a b}, H.so a b → b ∈ ids
  /-- A transaction that writes a key is in `ids`. -/
  writes : ∀ {t k}, H.Writes t k → t ∈ ids
  /-- A transaction with a read is in `ids`. -/
  reader : ∀ {t x}, x ∈ H.reads t → t ∈ ids
  /-- The writer of a read is in `ids`. -/
  writer : ∀ {t x}, x ∈ H.reads t → x.2 ∈ ids

theorem AbsHistory.Support.rel_left (hS : H.Support ids) (h : H.rel a b) : a ∈ ids := by
  rcases h with h | h
  · exact hS.so_left h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact hS.writer hx

theorem AbsHistory.Support.rel_right (hS : H.Support ids) (h : H.rel a b) : b ∈ ids := by
  rcases h with h | h
  · exact hS.so_right h
  · obtain ⟨x, hx, -⟩ := List.mem_map.mp h
    exact hS.reader hx

/-- `co` contains `so ∪ wr` and satisfies the axiom of level `I`. -/
def SatWith (I : Level) (H : AbsHistory τ κ) (co : τ → τ → Prop) : Prop :=
  H.rel ≤ co ∧ AxiomHolds H co I.premise

/-- The premise of each level is monotone in the commit order. -/
theorem Level.premise_mono_co (h : co ≤ co') (hp : I.premise H co t₂ t₃ j) :
    I.premise H co' t₂ t₃ j := by
  have hpc : Premise.pc H co t₂ t₃ j → Premise.pc H co' t₂ t₃ j :=
    fun ⟨t', h₁, h₂⟩ => ⟨t', ReflTransGen.mono h _ _ h₁, h₂⟩
  cases I with
  | rc => exact hp
  | ra => exact hp
  | cc => exact hp
  | pc => exact hpc hp
  | si =>
    rcases hp with hp | ⟨t', y, h₁, h₂, h₃, h₄⟩
    · exact Or.inl (hpc hp)
    · exact Or.inr ⟨t', y, ReflTransGen.mono h _ _ h₁, h _ _ h₂, h₃, h₄⟩
  | ser => exact h _ _ hp

/--
If two transitive relations agree on `ids`, the premise of each level for the first relation
implies the premise for the second relation.
-/
theorem Level.premise_reflect [IsTrans τ co] (hS : H.Support ids)
    (hagree : ∀ a ∈ ids, ∀ b ∈ ids, co a b → co' a b) (h₂ : t₂ ∈ ids) (h₃ : t₃ ∈ ids)
    (hp : I.premise H co t₂ t₃ j) : I.premise H co' t₂ t₃ j := by
  have hstar : ∀ t' ∈ ids, ReflTransGen co t₂ t' → ReflTransGen co' t₂ t' := by
    intro t' ht' h
    rcases reflTransGen_iff_eq_or_transGen.mp h with rfl | h
    · exact ReflTransGen.refl
    · rw [transGen_eq_self] at h
      exact ReflTransGen.single (hagree _ h₂ _ ht' h)
  have hpc : Premise.pc H co t₂ t₃ j → Premise.pc H co' t₂ t₃ j :=
    fun ⟨t', h₁, h₂⟩ => ⟨t', hstar t' (hS.rel_left h₂) h₁, h₂⟩
  cases I with
  | rc => exact hp
  | ra => exact hp
  | cc => exact hp
  | pc => exact hpc hp
  | si =>
    rcases hp with hp | ⟨t', y, h₁, h₂', h₃', h₄⟩
    · exact Or.inl (hpc hp)
    · exact Or.inr ⟨t', y, hstar t' (hS.writes h₃') h₁,
        hagree _ (hS.writes h₃') _ h₃ h₂', h₃', h₄⟩
  | ser => exact hagree _ h₂ _ h₃ hp

/--
**Finite commit orders.** Let `H.Support ids` and `ids.Nodup` hold. Then `H` satisfies `I` if and
only if a permutation `p` of `ids` exists such that `SatWith I H (ltOf p)`.
-/
theorem AbsHistory.sat_iff_exists_perm [DecidableEq τ] (hS : H.Support ids) (hnd : ids.Nodup) :
    H.Sat I ↔ ∃ p : List τ, p.Perm ids ∧ SatWith I H (ltOf p) := by
  constructor
  · rintro ⟨co, hco⟩
    have := hco.strictTotal
    obtain ⟨p, hperm, hpw⟩ := exists_perm_pairwise co ids hnd
    have hmem : ∀ {a}, a ∈ ids → a ∈ p := fun h => hperm.mem_iff.mpr h
    refine ⟨p, hperm, fun a b hab => ?_, fun t₃ j k t₁ t₂ hr hne hw hp => ?_⟩
    · exact (ltOf_iff_of_pairwise hpw (hmem (hS.rel_left hab)) (hmem (hS.rel_right hab))).mpr
        (hco.rel_le _ _ hab)
    · have hco' := hco.ax t₃ j k t₁ t₂ hr hne hw
        (Level.premise_mono_co (fun a b h => List.Pairwise.of_ltOf hpw h) hp)
      exact (ltOf_iff_of_pairwise hpw (hmem (hS.writes hw))
        (hmem (hS.writer (List.mem_of_getElem? hr)))).mpr hco'
  · rintro ⟨p, hperm, hrel, hax⟩
    obtain ⟨co, hco, hle⟩ := Acyclic.exists_strictTotalOrder (acyclic_ltOf p)
    have hmem : ∀ {a}, a ∈ ids → a ∈ p := fun h => hperm.mem_iff.mpr h
    have hagree : ∀ a ∈ ids, ∀ b ∈ ids, co a b → ltOf p a b := by
      intro a ha b hb hab
      have hne : a ≠ b := fun e => Std.Irrefl.irrefl (r := co) b (e ▸ hab)
      rcases ltOf_total (hmem ha) (hmem hb) hne with h | h
      · exact h
      · exact absurd (IsTrans.trans a b a hab (hle _ _ h)) (Std.Irrefl.irrefl a)
    refine ⟨co, hco, _root_.le_trans hrel hle, fun t₃ j k t₁ t₂ hr hne hw hp =>
      hle _ _ (hax t₃ j k t₁ t₂ hr hne hw ?_)⟩
    exact Level.premise_reflect hS hagree (hS.writes hw)
      (hS.reader (List.mem_of_getElem? hr)) hp

namespace History

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {H : History κ ν}

/-- The abstract history of `H` has its support in `H.ids`. -/
theorem toAbs_support (H : History κ ν) : H.toAbs.Support H.ids where
  so_left h := mem_ids.mpr (so.mem_left h)
  so_right h := mem_ids.mpr (so.mem_right h)
  writes h := mem_ids.mpr (mem_of_toAbs_writes h)
  reader h := mem_ids.mpr (mem_of_mem_reads h)
  writer h := mem_ids.mpr (writer_mem_of_mem_reads h)

/-- A concrete history `H` satisfies `I` if and only if a permutation `p` of `H.ids` exists such
that `SatWith I H.toAbs (ltOf p)`. -/
theorem sat_iff_exists_perm {I : Level} :
    H ⊨ I ↔ ∃ p : List TxnId, p.Perm H.ids ∧ SatWith I H.toAbs (ltOf p) :=
  AbsHistory.sat_iff_exists_perm (toAbs_support H) (nodup_ids H)

/-! ### The members of an edge or a path are in the history -/

section Members

variable {a b : TxnId}

/-- The two ends of an edge of `so ∪ wr` are in the history. -/
theorem mem_of_rel (h : H.toAbs.rel a b) : a ∈ H ∧ b ∈ H :=
  ⟨mem_ids.mp ((toAbs_support H).rel_left h), mem_ids.mp ((toAbs_support H).rel_right h)⟩

/-- The two ends of a write-read edge are in the history. -/
theorem mem_of_wr (h : H.toAbs.wr a b) : a ∈ H ∧ b ∈ H :=
  mem_of_rel (Or.inr h)

/-- The two ends of a path of `so ∪ wr` are in the history. -/
theorem mem_of_transGen_rel (h : TransGen H.toAbs.rel a b) : a ∈ H ∧ b ∈ H := by
  obtain ⟨_, hac, -⟩ := TransGen.head'_iff.mp h
  obtain ⟨_, -, hcb⟩ := TransGen.tail'_iff.mp h
  exact ⟨(mem_of_rel hac).1, (mem_of_rel hcb).2⟩

/-- An ancestor of a transaction of the history is in the history. -/
theorem reflTransGen_rel_mem (h : ReflTransGen H.toAbs.rel a b) (hb : b ∈ H) : a ∈ H := by
  rcases ReflTransGen.cases_head h with rfl | ⟨c, hac, -⟩
  · exact hb
  · exact (mem_of_rel hac).1

/-- Let the relation `so ∪ wr` be acyclic, and let `b` be a transaction of the history. Then an
ancestor of `b` in the same session does not have a larger index than `b`. -/
theorem idx_le_of_reflTransGen (hac : Acyclic H.toAbs.rel) (hs : a.sid = b.sid) (hb : b ∈ H)
    (h : ReflTransGen H.toAbs.rel a b) : a.idx ≤ b.idx := by
  by_contra hlt
  have hso : H.toAbs.rel b a := Or.inl ⟨hs.symm, Nat.lt_of_not_le hlt, reflTransGen_rel_mem h hb⟩
  exact hac.irrefl b (TransGen.head' hso h)

end Members

end History

end IsolationMonitoring
