module

public import IsolationMonitoring.Monitoring.Optimal.Basic
public import IsolationMonitoring.Monitoring.Pending.Embedding
public import IsolationMonitoring.Monitoring.Forget.StateMap
public import IsolationMonitoring.Monitoring.Staleness.Basic

/-!
# The empty input and exact checkers on writer-first inputs

Let all admissible inputs be writer-first. Let `w` and `l ++ w` be admissible.
Each external read in `w` has a writer in `w`. If the history of `l` satisfies the level,
both extensions give the same verdict. On a class that contains `[]`, exactness then gives
the initial state for each input in the class that satisfies the level. If two such inputs
are distinguishable, no correct checker is exact on this class.

## Main definitions

* `AbsHistory.sum H₁ H₂`: the abstract history with the transactions of `H₁` and of `H₂`. Each
  transaction of `H₁` is a session predecessor of each transaction of `H₂`.
* `History.shift H t`: the identifier `t` moved behind the transactions of `H` in its session.
* `History.split H t`: the identifier `t` as an identifier of `H` or as a moved identifier.

## Main statements

* `AbsHistory.Sat.sum`: if two abstract histories satisfy a level, their sum satisfies the level.
* `History.session_ofTrace_append`: a session of the history of `l ++ w` is the session of `l`
  and then the session of `w`.
* `History.sat_append_iff`: let the history of `l ++ w` be differentiated. Let each external read
  of `l` have a writer in `l`, and let each external read of `w` have a writer in `w`. Then the
  history of `l ++ w` satisfies a level if and only if the histories of `l` and of `w` satisfy
  the level.
* `OnlineChecker.not_distinguishable_nil`: let each admissible input be writer-first. Then the
  empty input is not distinguishable from an input whose history satisfies the level.
* `OnlineChecker.Exact.run_eq_nil`: assume all admissible inputs are writer-first. An exact
  checker on a class with the empty input is in its initial state after each input of the
  class whose history satisfies the level.
* `OnlineChecker.not_exact_of_distinguishable`: assume all admissible inputs are writer-first.
  Let the class contain the empty input and two distinguishable inputs whose histories satisfy
  the level. Then no correct checker is exact on the class.
* `OnlineChecker.not_exact_writerFirst`: an instance with three inputs for the writer-first
  inputs and each level.
* `OnlineChecker.not_exact_stale`: for each level and `2 ≤ d`, no checker correct on
  `Admissible.stale d` is exact on a class that contains `twoWrites 0 1`, `twoWrites 2 3`
  and `twoWrites 1 0`.
-/

@[expose] public section

namespace IsolationMonitoring

open Relation

/-! ### The sum of two abstract histories -/

namespace AbsHistory

variable {τ₁ τ₂ κ : Type*} {H₁ : AbsHistory τ₁ κ} {H₂ : AbsHistory τ₂ κ}
  {co₁ : τ₁ → τ₁ → Prop} {co₂ : τ₂ → τ₂ → Prop} {I : Level} {j : ℕ} {k : κ}

/--
The sum of two abstract histories. It has the transactions, the writes and the reads of the two
histories. Each transaction of the first history is a session predecessor of each transaction of
the second history.
-/
def sum (H₁ : AbsHistory τ₁ κ) (H₂ : AbsHistory τ₂ κ) : AbsHistory (τ₁ ⊕ τ₂) κ where
  so := Sum.Lex H₁.so H₂.so
  writeKeys := Sum.elim H₁.writeKeys H₂.writeKeys
  reads := Sum.elim (fun t => (H₁.reads t).map (Prod.map id Sum.inl))
    (fun t => (H₂.reads t).map (Prod.map id Sum.inr))

/-- A read of a transaction of the first history is a read in the first history. -/
theorem getElem?_sum_reads_inl {y : τ₁} {t : τ₁ ⊕ τ₂}
    (h : ((H₁.sum H₂).reads (.inl y))[j]? = some (k, t)) :
    ∃ x, t = .inl x ∧ (H₁.reads y)[j]? = some (k, x) := by
  have h' : ((H₁.reads y)[j]?).map (Prod.map id Sum.inl) = some (k, t) := by
    rw [← List.getElem?_map]
    exact h
  obtain ⟨⟨k', x⟩, hx, e⟩ := Option.map_eq_some_iff.mp h'
  simp only [Prod.map_apply, id, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨x, rfl, hx⟩

/-- A read of a transaction of the second history is a read in the second history. -/
theorem getElem?_sum_reads_inr {y : τ₂} {t : τ₁ ⊕ τ₂}
    (h : ((H₁.sum H₂).reads (.inr y))[j]? = some (k, t)) :
    ∃ x, t = .inr x ∧ (H₂.reads y)[j]? = some (k, x) := by
  have h' : ((H₂.reads y)[j]?).map (Prod.map id Sum.inr) = some (k, t) := by
    rw [← List.getElem?_map]
    exact h
  obtain ⟨⟨k', x⟩, hx, e⟩ := Option.map_eq_some_iff.mp h'
  simp only [Prod.map_apply, id, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨x, rfl, hx⟩

theorem sum_wr_inl {a : τ₁ ⊕ τ₂} {y : τ₁} :
    (H₁.sum H₂).wr a (.inl y) ↔ ∃ x, a = .inl x ∧ H₁.wr x y := by
  simp only [wr, sum, Sum.elim_inl, List.map_map, List.mem_map, Function.comp_apply,
    Prod.map_snd]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.2, rfl, p, hp, rfl⟩
  · rintro ⟨x, rfl, p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩

theorem sum_wr_inr {a : τ₁ ⊕ τ₂} {y : τ₂} :
    (H₁.sum H₂).wr a (.inr y) ↔ ∃ x, a = .inr x ∧ H₂.wr x y := by
  simp only [wr, sum, Sum.elim_inr, List.map_map, List.mem_map, Function.comp_apply,
    Prod.map_snd]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.2, rfl, p, hp, rfl⟩
  · rintro ⟨x, rfl, p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩

/-- A predecessor of a transaction of the first history is in the first history. -/
theorem sum_rel_inl_iff {a : τ₁ ⊕ τ₂} {y : τ₁} :
    (H₁.sum H₂).rel a (.inl y) ↔ ∃ x, a = .inl x ∧ H₁.rel x y := by
  rw [rel_iff, sum_wr_inl]
  constructor
  · rintro (h | ⟨x, rfl, h⟩)
    · cases a with
      | inl x => exact ⟨x, rfl, Or.inl (Sum.lex_inl_inl.mp h)⟩
      | inr x => exact absurd h Sum.lex_inr_inl
    · exact ⟨x, rfl, Or.inr h⟩
  · rintro ⟨x, rfl, h | h⟩
    · exact Or.inl (Sum.Lex.inl h)
    · exact Or.inr ⟨x, rfl, h⟩

theorem sum_rel_inl_inl {x y : τ₁} : (H₁.sum H₂).rel (.inl x) (.inl y) ↔ H₁.rel x y := by
  rw [sum_rel_inl_iff]
  constructor
  · rintro ⟨x', e, h⟩
    rw [Sum.inl.inj e]
    exact h
  · exact fun h => ⟨x, rfl, h⟩

theorem sum_rel_inr_inr {x y : τ₂} : (H₁.sum H₂).rel (.inr x) (.inr y) ↔ H₂.rel x y := by
  rw [rel_iff, sum_wr_inr]
  constructor
  · rintro (h | ⟨x', e, h⟩)
    · exact Or.inl (Sum.lex_inr_inr.mp h)
    · rw [Sum.inr.inj e]
      exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (Sum.Lex.inr h)
    · exact Or.inr ⟨x, rfl, h⟩

/-- A path to a transaction of the first history is a path of the first history. -/
theorem transGen_sum_rel_inl {a : τ₁ ⊕ τ₂} {y : τ₁} (h : TransGen (H₁.sum H₂).rel a (.inl y)) :
    ∃ x, a = .inl x ∧ TransGen H₁.rel x y := by
  induction h using TransGen.head_induction_on with
  | single hab =>
    obtain ⟨x, rfl, hxy⟩ := sum_rel_inl_iff.mp hab
    exact ⟨x, rfl, TransGen.single hxy⟩
  | head hac _ ih =>
    obtain ⟨x', rfl, hx'⟩ := ih
    obtain ⟨x, rfl, hxx'⟩ := sum_rel_inl_iff.mp hac
    exact ⟨x, rfl, TransGen.head hxx' hx'⟩

/-- A path from a transaction of the second history is a path of the second history. -/
theorem transGen_sum_rel_inr {x : τ₂} {b : τ₁ ⊕ τ₂} (h : TransGen (H₁.sum H₂).rel (.inr x) b) :
    ∃ y, b = .inr y ∧ TransGen H₂.rel x y := by
  induction h with
  | @single b hab =>
    cases b with
    | inl y =>
      obtain ⟨_, e, -⟩ := sum_rel_inl_iff.mp hab
      cases e
    | inr y => exact ⟨y, rfl, TransGen.single (sum_rel_inr_inr.mp hab)⟩
  | @tail b c _ hbc ih =>
    obtain ⟨y, rfl, hy⟩ := ih
    cases c with
    | inl z =>
      obtain ⟨_, e, -⟩ := sum_rel_inl_iff.mp hbc
      cases e
    | inr z => exact ⟨z, rfl, TransGen.tail hy (sum_rel_inr_inr.mp hbc)⟩

/-- In the order of the sum, a predecessor of a transaction of the first history is in the first
history. -/
theorem reflTransGen_lex_inl {a : τ₁ ⊕ τ₂} {y : τ₁}
    (h : ReflTransGen (Sum.Lex co₁ co₂) a (.inl y)) :
    ∃ x, a = .inl x ∧ ReflTransGen co₁ x y := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨y, rfl, ReflTransGen.refl⟩
  | @head a c hac _ ih =>
    obtain ⟨x', rfl, hx'⟩ := ih
    cases a with
    | inl x => exact ⟨x, rfl, ReflTransGen.head (Sum.lex_inl_inl.mp hac) hx'⟩
    | inr x => exact absurd hac Sum.lex_inr_inl

/-- In the order of the sum, a successor of a transaction of the second history is in the second
history. -/
theorem reflTransGen_lex_inr {x : τ₂} {b : τ₁ ⊕ τ₂}
    (h : ReflTransGen (Sum.Lex co₁ co₂) (.inr x) b) :
    ∃ y, b = .inr y ∧ ReflTransGen co₂ x y := by
  induction h with
  | refl => exact ⟨x, rfl, ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨y, rfl, hy⟩ := ih
    cases c with
    | inl z => exact absurd hbc Sum.lex_inr_inl
    | inr z => exact ⟨z, rfl, ReflTransGen.tail hy (Sum.lex_inr_inr.mp hbc)⟩

/-- A premise between two transactions of the first history is a premise of the first
history. -/
theorem premise_sum_inl {x₂ x₃ : τ₁}
    (hp : I.premise (H₁.sum H₂) (Sum.Lex co₁ co₂) (.inl x₂) (.inl x₃) j) :
    I.premise H₁ co₁ x₂ x₃ j := by
  have hpc : Premise.pc (H₁.sum H₂) (Sum.Lex co₁ co₂) (.inl x₂) (.inl x₃) j →
      Premise.pc H₁ co₁ x₂ x₃ j := by
    rintro ⟨t', h₁, h₂⟩
    obtain ⟨x', rfl, hrel⟩ := sum_rel_inl_iff.mp h₂
    obtain ⟨x, e, hco⟩ := reflTransGen_lex_inl h₁
    rw [Sum.inl.inj e]
    exact ⟨x', hco, hrel⟩
  cases I with
  | rc =>
    obtain ⟨i, hij, hi⟩ := hp
    refine ⟨i, hij, ?_⟩
    have hi' : (((H₁.reads x₃)[i]?).map (Prod.map id Sum.inl)).map Prod.snd =
        some (Sum.inl x₂ : τ₁ ⊕ τ₂) := by
      rw [← List.getElem?_map]
      exact hi
    cases hr : (H₁.reads x₃)[i]? with
    | none => simp [hr] at hi'
    | some p =>
      simp only [hr, Option.map_some, Prod.map_snd, Option.some.injEq, Sum.inl.injEq] at hi'
      simp [hi']
  | ra => exact sum_rel_inl_inl.mp hp
  | cc =>
    obtain ⟨x, e, h⟩ := transGen_sum_rel_inl hp
    rw [Sum.inl.inj e]
    exact h
  | pc => exact hpc hp
  | si =>
    rcases hp with hp | ⟨t', y, h₁, h₂, h₃, h₄⟩
    · exact Or.inl (hpc hp)
    · cases t' with
      | inl x' =>
        obtain ⟨x, e, hco⟩ := reflTransGen_lex_inl h₁
        rw [Sum.inl.inj e]
        exact Or.inr ⟨x', y, hco, Sum.lex_inl_inl.mp h₂, h₃, h₄⟩
      | inr x' => exact absurd h₂ Sum.lex_inr_inl
  | ser => exact Sum.lex_inl_inl.mp hp

/-- A premise between two transactions of the second history is a premise of the second
history. -/
theorem premise_sum_inr {x₂ x₃ : τ₂}
    (hp : I.premise (H₁.sum H₂) (Sum.Lex co₁ co₂) (.inr x₂) (.inr x₃) j) :
    I.premise H₂ co₂ x₂ x₃ j := by
  have hpc : Premise.pc (H₁.sum H₂) (Sum.Lex co₁ co₂) (.inr x₂) (.inr x₃) j →
      Premise.pc H₂ co₂ x₂ x₃ j := by
    rintro ⟨t', h₁, h₂⟩
    obtain ⟨y', rfl, hco⟩ := reflTransGen_lex_inr h₁
    exact ⟨y', hco, sum_rel_inr_inr.mp h₂⟩
  cases I with
  | rc =>
    obtain ⟨i, hij, hi⟩ := hp
    refine ⟨i, hij, ?_⟩
    have hi' : (((H₂.reads x₃)[i]?).map (Prod.map id Sum.inr)).map Prod.snd =
        some (Sum.inr x₂ : τ₁ ⊕ τ₂) := by
      rw [← List.getElem?_map]
      exact hi
    cases hr : (H₂.reads x₃)[i]? with
    | none => simp [hr] at hi'
    | some p =>
      simp only [hr, Option.map_some, Prod.map_snd, Option.some.injEq, Sum.inr.injEq] at hi'
      simp [hi']
  | ra => exact sum_rel_inr_inr.mp hp
  | cc =>
    obtain ⟨y, e, h⟩ := transGen_sum_rel_inr hp
    rw [Sum.inr.inj e]
    exact h
  | pc => exact hpc hp
  | si =>
    rcases hp with hp | ⟨t', y, h₁, h₂, h₃, h₄⟩
    · exact Or.inl (hpc hp)
    · obtain ⟨y', rfl, hco⟩ := reflTransGen_lex_inr h₁
      exact Or.inr ⟨y', y, hco, Sum.lex_inr_inr.mp h₂, h₃, h₄⟩
  | ser => exact Sum.lex_inr_inr.mp hp

/--
**The sum of two histories.** If two abstract histories satisfy a level, their sum satisfies the
level. The commit order puts the first history before the second history.
-/
theorem Sat.sum (h₁ : H₁.Sat I) (h₂ : H₂.Sat I) : (H₁.sum H₂).Sat I := by
  obtain ⟨co₁, hco₁⟩ := h₁
  obtain ⟨co₂, hco₂⟩ := h₂
  have := hco₁.strictTotal
  have := hco₂.strictTotal
  have hst : IsStrictTotalOrder (τ₁ ⊕ τ₂) (Sum.Lex co₁ co₂) := {}
  have hrel : (H₁.sum H₂).rel ≤ Sum.Lex co₁ co₂ := by
    rintro a (y | y) hab
    · obtain ⟨x, rfl, h⟩ := sum_rel_inl_iff.mp hab
      exact Sum.Lex.inl (hco₁.rel_le _ _ h)
    · cases a with
      | inl x => exact Sum.Lex.sep _ _
      | inr x => exact Sum.Lex.inr (hco₂.rel_le _ _ (sum_rel_inr_inr.mp hab))
  refine ⟨Sum.Lex co₁ co₂, hst, hrel, ?_⟩
  intro t₃ j k t₁ t₂ hr hne hw hp
  cases t₃ with
  | inl y₃ =>
    obtain ⟨x₁, rfl, hr₁⟩ := getElem?_sum_reads_inl hr
    cases t₂ with
    | inl x₂ =>
      exact Sum.Lex.inl (hco₁.ax y₃ j k x₁ x₂ hr₁ (fun e => hne (congrArg Sum.inl e)) hw
        (premise_sum_inl hp))
    | inr x₂ =>
      have hser : Sum.Lex co₁ co₂ (.inr x₂) (.inl y₃) :=
        Level.premise_mono hrel (Level.le_ser I) hp
      exact absurd hser Sum.lex_inr_inl
  | inr y₃ =>
    obtain ⟨x₁, rfl, hr₁⟩ := getElem?_sum_reads_inr hr
    cases t₂ with
    | inl x₂ => exact Sum.Lex.sep _ _
    | inr x₂ =>
      exact Sum.Lex.inr (hco₂.ax y₃ j k x₁ x₂ hr₁ (fun e => hne (congrArg Sum.inr e)) hw
        (premise_sum_inr hp))

end AbsHistory

/-! ### The history of two lists of arrivals -/

/-- Two equal lists are sublists of each other. -/
theorem List.Sublist.of_eq' {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) : l₁.Sublist l₂ :=
  h ▸ List.Sublist.refl l₁

namespace History

variable {κ ν : Type} {H : History κ ν} {l w : List (Arrival κ ν)} {t a b : TxnId}

/-- A session of the history of `l ++ w` is the session of `l` and then the session of `w`. -/
theorem session_ofTrace_append (l w : List (Arrival κ ν)) (s : ℕ) :
    (ofTrace (l ++ w)).session s = (ofTrace l).session s ++ (ofTrace w).session s := by
  simp only [session_ofTrace, List.filter_append, List.map_append]

/-- The identifier `t` moved behind the transactions of `H` in its session. -/
def shift (H : History κ ν) (t : TxnId) : TxnId := ⟨t.sid, (H.session t.sid).length + t.idx⟩

/-- The inverse of `shift` on the identifiers that are not in `H`. -/
def unshift (H : History κ ν) (t : TxnId) : TxnId := ⟨t.sid, t.idx - (H.session t.sid).length⟩

theorem unshift_shift (H : History κ ν) (t : TxnId) : H.unshift (H.shift t) = t := by
  simp [shift, unshift]

theorem shift_unshift (h : t ∉ H) : H.shift (H.unshift t) = t := by
  obtain ⟨s, i⟩ := t
  have h' : (H.session s).length ≤ i := Nat.le_of_not_lt h
  simp only [shift, unshift, TxnId.mk.injEq, true_and]
  omega

theorem shift_injective (H : History κ ν) : Function.Injective H.shift := fun a b h => by
  rw [← unshift_shift H a, h, unshift_shift]

/-- A moved identifier is not in `H`. -/
theorem shift_notMem (H : History κ ν) (t : TxnId) : H.shift t ∉ H := by
  simp [mem_def, shift]

/-- The identifier `t` as an identifier of `H`, or as a moved identifier. -/
def split (H : History κ ν) (t : TxnId) : TxnId ⊕ TxnId :=
  if t ∈ H then .inl t else .inr (H.unshift t)

theorem split_of_mem (h : t ∈ H) : H.split t = .inl t := by
  simp [split, h]

theorem split_of_notMem (h : t ∉ H) : H.split t = .inr (H.unshift t) := by
  simp [split, h]

theorem split_shift (H : History κ ν) (t : TxnId) : H.split (H.shift t) = .inr t := by
  rw [split_of_notMem (shift_notMem H t), unshift_shift]

theorem split_injective (H : History κ ν) : Function.Injective H.split := by
  intro a b h
  by_cases ha : a ∈ H <;> by_cases hb : b ∈ H
  · rw [split_of_mem ha, split_of_mem hb] at h
    exact Sum.inl.inj h
  · rw [split_of_mem ha, split_of_notMem hb] at h
    cases h
  · rw [split_of_notMem ha, split_of_mem hb] at h
    cases h
  · rw [split_of_notMem ha, split_of_notMem hb] at h
    rw [← shift_unshift ha, ← shift_unshift hb, Sum.inr.inj h]

/-- The moved identifiers of the history of `l ++ w` are the identifiers of the history of `w`. -/
theorem shift_mem_append : (ofTrace l).shift t ∈ ofTrace (l ++ w) ↔ t ∈ ofTrace w := by
  simp only [mem_def, shift, session_ofTrace_append, List.length_append]
  omega

/-- The transaction of a moved identifier is the transaction of the identifier in `w`. -/
theorem txn_shift_append (l w : List (Arrival κ ν)) (t : TxnId) :
    (ofTrace (l ++ w)).txn ((ofTrace l).shift t) = (ofTrace w).txn t := by
  simp only [txn, shift, session_ofTrace_append]
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- The session order of `w` is a session order between moved identifiers. -/
theorem so_shift_append (h : (ofTrace w).so a b) :
    (ofTrace (l ++ w)).so ((ofTrace l).shift a) ((ofTrace l).shift b) := by
  refine ⟨h.1, ?_, shift_mem_append.mpr h.2.2⟩
  have h₁ : a.sid = b.sid := h.1
  have h₂ : a.idx < b.idx := h.2.1
  simp only [shift, h₁]
  omega

variable [DecidableEq κ] [DecidableEq ν] {k : κ} {v : ν} {I : Level}

/-- The writer of a value in `w` is the moved writer in the history of `l ++ w`. -/
theorem writer?_shift_append (hd : (ofTrace (l ++ w)).Differentiated) {x : TxnId}
    (hx : (ofTrace w).writer? k v = some x) :
    (ofTrace (l ++ w)).writer? k v = some ((ofTrace l).shift x) := by
  refine (writer?_eq_some_iff hd).mpr ⟨shift_mem_append.mpr (mem_of_writer? hx), ?_⟩
  rw [txn_shift_append]
  exact lastWrite_of_writer? hx

/-- The map `shift` sends the history of `w` into the history of `l ++ w`. -/
theorem embeds_shift (hd : (ofTrace (l ++ w)).Differentiated) :
    Pending.Embeds (ofTrace w).toAbs (ofTrace (l ++ w)).toAbs (ofTrace l).shift where
  so h := so_shift_append h
  writes h := by
    rw [toAbs_writes_iff] at h ⊢
    rwa [txn_shift_append]
  reads t := by
    rw [toAbs_reads, toAbs_reads, txn_shift_append, List.map_filterMap]
    refine List.filterMap_sublist_of_imp (fun kv x hx => ?_) _
    simp only [resolve, Option.map_map, Option.map_eq_some_iff] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨(ofTrace l).shift y, writer?_shift_append hd hy, rfl⟩
  writer_inj _ _ e := shift_injective _ e
  reader_inj _ e := shift_injective _ e

/--
The map `split` sends the history of `l ++ w` into the sum of the histories of `l` and of `w`.
Each external read of `l` has a writer in `l`, and each external read of `w` has a writer in
`w`.
-/
theorem embeds_split (hd : (ofTrace (l ++ w)).Differentiated)
    (hl : (ofTrace l).ReadsResolved) (hw : (ofTrace w).ReadsResolved) :
    Pending.Embeds (ofTrace (l ++ w)).toAbs ((ofTrace l).toAbs.sum (ofTrace w).toAbs)
      (ofTrace l).split where
  so := by
    intro a b hab
    change Sum.Lex (ofTrace l).so (ofTrace w).so _ _
    by_cases ha : a ∈ ofTrace l <;> by_cases hb : b ∈ ofTrace l
    · rw [split_of_mem ha, split_of_mem hb]
      exact Sum.Lex.inl ⟨hab.1, hab.2.1, hb⟩
    · rw [split_of_mem ha, split_of_notMem hb]
      exact Sum.Lex.sep _ _
    · exact absurd (so.mem_left (H := ofTrace l) ⟨hab.1, hab.2.1, hb⟩) ha
    · rw [split_of_notMem ha, split_of_notMem hb]
      refine Sum.Lex.inr ⟨hab.1, ?_, (shift_mem_append (l := l)).mp ?_⟩
      · have h₁ : a.sid = b.sid := hab.1
        have h₂ : a.idx < b.idx := hab.2.1
        have h₃ : ((ofTrace l).session a.sid).length ≤ a.idx := Nat.le_of_not_lt ha
        simp only [unshift, ← h₁]
        omega
      · rw [shift_unshift hb]
        exact hab.2.2
  writes := by
    intro t k h
    rw [toAbs_writes_iff] at h
    by_cases ht : t ∈ ofTrace l
    · rw [split_of_mem ht]
      change ((ofTrace l).txn t).Writes k
      rwa [← txn_of_le (ofTrace_le_of_prefix (List.prefix_append l w)) ht]
    · rw [split_of_notMem ht]
      change ((ofTrace w).txn ((ofTrace l).unshift t)).Writes k
      rwa [← txn_shift_append l w, shift_unshift ht]
  reads t := by
    by_cases ht : t ∈ ofTrace l
    · rw [split_of_mem ht]
      change (((ofTrace (l ++ w)).toAbs.reads t).map (Prod.map id (ofTrace l).split)).Sublist
        (((ofTrace l).toAbs.reads t).map (Prod.map id Sum.inl))
      have hle := ofTrace_le_of_prefix (List.prefix_append l w)
      rw [toAbs_reads, toAbs_reads, txn_of_le hle ht, List.map_filterMap, List.map_filterMap]
      refine List.Sublist.of_eq' (List.filterMap_congr rfl fun kv hkv => ?_)
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hl t (mem_ids.mpr ht) kv hkv)
      simp only [resolve, hx, writer?_of_le hle hd hx, Option.map_some, Prod.map_apply, id,
        split_of_mem (mem_of_writer? hx)]
    · rw [split_of_notMem ht]
      change (((ofTrace (l ++ w)).toAbs.reads t).map (Prod.map id (ofTrace l).split)).Sublist
        (((ofTrace w).toAbs.reads ((ofTrace l).unshift t)).map (Prod.map id Sum.inr))
      have htxn : (ofTrace (l ++ w)).txn t = (ofTrace w).txn ((ofTrace l).unshift t) := by
        rw [← txn_shift_append l w, shift_unshift ht]
      rw [toAbs_reads, toAbs_reads, htxn, List.map_filterMap, List.map_filterMap]
      refine List.Sublist.of_eq' (List.filterMap_congr rfl fun kv hkv => ?_)
      have hu : (ofTrace l).unshift t ∈ ofTrace w := by
        by_contra hn
        rw [txn_of_notMem hn] at hkv
        exact absurd hkv List.not_mem_nil
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hw _ (mem_ids.mpr hu) kv hkv)
      simp only [resolve, hx, writer?_shift_append hd hx, Option.map_some, Prod.map_apply, id,
        split_shift]
  writer_inj _ _ e := split_injective _ e
  reader_inj _ e := split_injective _ e

/--
**The history of two lists of arrivals.** Let the history of `l ++ w` be differentiated. Let each
external read of `l` have a writer in `l`, and let each external read of `w` have a writer in
`w`. Then the history of `l ++ w` satisfies a level if and only if the histories of `l` and of
`w` satisfy the level.
-/
theorem sat_append_iff (hd : (ofTrace (l ++ w)).Differentiated)
    (hl : (ofTrace l).ReadsResolved) (hw : (ofTrace w).ReadsResolved) :
    ofTrace (l ++ w) ⊨ I ↔ ofTrace l ⊨ I ∧ ofTrace w ⊨ I :=
  ⟨fun h => ⟨h.of_le (ofTrace_le_of_prefix (List.prefix_append l w)) hd, (embeds_shift hd).sat h⟩,
    fun h => (embeds_split hd hl hw).sat (AbsHistory.Sat.sum h.1 h.2)⟩

end History

/-! ### The empty input -/

namespace OnlineChecker

open History

variable {κ ν : Type} [DecidableEq κ] [DecidableEq ν] {C : OnlineChecker κ ν} {I : Level}
  {A P : List (Arrival κ ν) → Prop} {l l₁ l₂ : List (Arrival κ ν)}

/--
**The empty input is not distinguishable from an input that satisfies the level.** Let each
admissible input be writer-first, and let the history of `l` satisfy the level `I`. Then no
common admissible continuation gives different verdicts after the empty input and after `l`.
Each external read of such a continuation has its writer in that continuation.
-/
theorem not_distinguishable_nil (hA : ∀ l, A l → Admissible.writerFirst l)
    (hl : ofTrace l ⊨ I) : ¬ Distinguishable I A [] l := by
  rintro ⟨w, h₁, h₂, hne⟩
  have hw : Admissible.writerFirst w := hA _ h₁
  have hlw : Admissible.writerFirst (l ++ w) := hA _ h₂
  refine hne ?_
  rw [List.nil_append, sat_append_iff hlw.differentiated
    (hlw.of_prefix (List.prefix_append l w)).readsResolved hw.readsResolved]
  exact ⟨fun h => ⟨hl, h⟩, fun h => h.2⟩

/--
Let each admissible input be writer-first. An exact checker on a class with the empty input is in
its initial state after each input of the class whose history satisfies the level.
-/
theorem Exact.run_eq_nil (hA : ∀ l, A l → Admissible.writerFirst l) (h : C.Exact I A P)
    (h₀ : P []) (hP : P l) (hl : ofTrace l ⊨ I) : C.run l = C.run [] :=
  (h.run_eq h₀ hP (not_distinguishable_nil hA hl)).symm

/--
**No correct checker is exact on a class with the empty input and two distinguishable inputs.**
Let each admissible input be writer-first. Let the class `P` contain the empty input and two
distinguishable inputs whose histories satisfy the level. Then no checker that is correct on the
admissible inputs is exact on `P`.
-/
theorem not_exact_of_distinguishable (hA : ∀ l, A l → Admissible.writerFirst l)
    (hm : C.Monitors I A) (h₀ : P []) (h₁ : P l₁) (h₂ : P l₂) (hs₁ : ofTrace l₁ ⊨ I)
    (hs₂ : ofTrace l₂ ⊨ I) (hd : Distinguishable I A l₁ l₂) : ¬ C.Exact I A P :=
  fun h => hm.run_ne_of_distinguishable hd
    ((h.run_eq_nil hA h₀ h₁ hs₁).trans (h.run_eq_nil hA h₀ h₂ hs₂).symm)

open Forget Staleness

/-- No checker that is correct on the writer-first inputs is exact on a class with the empty
input and the two orders of two writes of one session. This holds for each level. -/
theorem not_exact_writerFirst (I : Level) {C : OnlineChecker ℕ ℕ}
    (hm : C.Monitors I Admissible.writerFirst) {P : List (Arrival ℕ ℕ) → Prop} (h₀ : P [])
    (h₁ : P (twoWrites 0 1)) (h₂ : P (twoWrites 1 0)) :
    ¬ C.Exact I Admissible.writerFirst P :=
  not_exact_of_distinguishable (fun _ h => h) hm h₀ h₁ h₂
    (Sat.mono (Level.le_ser I) (by decide +kernel))
    (Sat.mono (Level.le_ser I) (by decide +kernel)) (distinguishable_twoWrites I)

/-! ### Inputs with arrival staleness `d` -/

omit [DecidableEq ν] in
/-- An input without external reads satisfies the condition on the staleness of the reads. -/
theorem fresh_of_extReads_eq_nil {d : ℕ} (h : ∀ a ∈ l, a.txn.extReads = []) : Fresh d l := by
  intro p a hp kv hkv
  have ha : a ∈ l := hp.subset (by simp)
  rw [h a ha] at hkv
  cases hkv

theorem stale_twoWrites_zero_one (d : ℕ) : Admissible.stale d (twoWrites 0 1) :=
  Admissible.stale_iff.mpr ⟨by decide +kernel, by decide +kernel,
    fresh_of_extReads_eq_nil (by decide)⟩

theorem stale_twoWrites_one_zero (d : ℕ) : Admissible.stale d (twoWrites 1 0) :=
  Admissible.stale_iff.mpr ⟨by decide +kernel, by decide +kernel,
    fresh_of_extReads_eq_nil (by decide)⟩

/-- The two orders of the writes `0` and `1` are distinguishable on the inputs with arrival
staleness `d`, for `2 ≤ d` and each level from Read Atomic to Serializability. The continuation
is one read of the value `0` in session `0`. -/
theorem distinguishable_twoWrites_stale {d : ℕ} (hd : 2 ≤ d) (hI : .ra ≤ I) :
    Distinguishable I (Admissible.stale d) (twoWrites 0 1) (twoWrites 1 0) := by
  refine ⟨[⟨0, ⟨[.read 0 0]⟩⟩], ?_, ?_, fun h => ?_⟩
  · exact stale_append_read_iff.mpr ⟨stale_twoWrites_zero_one d,
      List.take_subset_take_left _ hd (by decide)⟩
  · exact stale_append_read_iff.mpr ⟨stale_twoWrites_one_zero d,
      List.take_subset_take_left _ hd (by decide)⟩
  · exact (by decide +kernel : ¬ ofTrace (twoWrites 0 1 ++ [⟨0, ⟨[.read 0 0]⟩⟩]) ⊨ .ra)
      ((h.mpr (Sat.mono (Level.le_ser I) (by decide +kernel))).mono hI)

/-- For Read Committed and arrival staleness at least two, two reads in one transaction
distinguish the two orders of the writes. -/
theorem distinguishable_twoWrites_stale_rc {d : ℕ} (hd : 2 ≤ d) :
    Distinguishable .rc (Admissible.stale d) (twoWrites 0 1) (twoWrites 1 0) := by
  refine ⟨[⟨0, ⟨[.read 0 0, .read 0 1]⟩⟩], Admissible.stale.mono hd ?_,
    Admissible.stale.mono hd ?_, ?_⟩
  · exact ⟨by decide +kernel, fresh_concat.mpr ⟨(stale_twoWrites_zero_one 2).2, by decide⟩⟩
  · exact ⟨by decide +kernel, fresh_concat.mpr ⟨(stale_twoWrites_one_zero 2).2, by decide⟩⟩
  · decide +kernel

/--
For each level and `2 ≤ d`, no checker correct on `Admissible.stale d` is exact on a class
that contains `twoWrites 0 1`, `twoWrites 2 3` and `twoWrites 1 0`. The first and third
inputs are distinguishable. The second input shares no value with the other two.
No common admissible continuation distinguishes it from either one.
-/
theorem not_exact_stale {d : ℕ} (hd : 2 ≤ d) {C : OnlineChecker ℕ ℕ}
    (hC : C.Monitors I (Admissible.stale d)) {P : List (Arrival ℕ ℕ) → Prop}
    (h₁ : P (twoWrites 0 1)) (h₂ : P (twoWrites 2 3)) (h₃ : P (twoWrites 1 0)) :
    ¬ C.Exact I (Admissible.stale d) P := by
  have hclean : ∀ l : List (Arrival ℕ ℕ), Admissible.stale d l → Targets.Clean l :=
    fun l h => h.1.clean
  refine not_exact_of_not_trans hC h₁ h₂ h₃ ?_ ?_ ?_
  · exact fun h => not_distinguishable_twoWrites I (by omega) (h.mono hclean)
  · exact fun h => not_distinguishable_twoWrites I (by omega) (h.mono hclean)
  · by_cases hI : I = .rc
    · subst I
      exact distinguishable_twoWrites_stale_rc hd
    · exact distinguishable_twoWrites_stale hd (Level.ra_le_of_ne_rc hI)

end OnlineChecker

end IsolationMonitoring
