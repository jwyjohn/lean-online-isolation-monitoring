module

public import IsolationMonitoring.Foundations.LinearExtension
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Sort

/-!
# The position order of a list

A list with no duplicate gives a strict total order on its elements. The framework uses lists as
finite commit orders and as serial schedules.

## Main definitions

* `ltOf p a b`: `a` and `b` are elements of `p` and the first position of `a` is before the
  first position of `b`. This relation is decidable.

## Main statements

* `ltOf_total`: two different elements of `p` are comparable.
* `acyclic_ltOf`: the position order is acyclic.
* `ltOf_append_cons_left`, `ltOf_append_cons_right`: the elements before and after a position.
* `ltOf_concat`: the position order after a new last element.
* `exists_perm_pairwise`: for each strict total order, each list with no duplicate has a sorted
  permutation.
* `ltOf_iff_of_pairwise`: on a sorted list, the position order is the order.
-/

@[expose] public section

namespace IsolationMonitoring

/-- A condition on each prefix with a last element is a condition on each element of
`List.inits`. -/
theorem List.forall_prefix_concat_iff {α : Type*} {l : List α} {P : List α → α → Prop} :
    (∀ p a, p ++ [a] <+: l → P p a) ↔ ∀ q ∈ l.inits, ∀ a ∈ q.getLast?, P q.dropLast a := by
  constructor
  · intro h q hq a ha
    obtain ⟨p, rfl⟩ : ∃ p, q = p ++ [a] := by
      rcases List.eq_nil_or_concat q with rfl | ⟨p, b, rfl⟩
      · simp at ha
      · exact ⟨p, by simpa using ha⟩
    have := h p a ((List.mem_inits _ _).mp hq)
    simpa using this
  · intro h p a hp
    have := h (p ++ [a]) ((List.mem_inits _ _).mpr hp) a (by simp)
    simpa using this

/-- Two equal lists are sublists of each other. -/
theorem List.Sublist.of_eq' {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) : l₁.Sublist l₂ :=
  h ▸ List.Sublist.refl l₁

variable {α : Type*} [DecidableEq α] {p p₁ p₂ : List α} {a b t : α}

/-- The position order of a list. -/
def ltOf (p : List α) (a b : α) : Prop := a ∈ p ∧ b ∈ p ∧ p.idxOf a < p.idxOf b

instance (p : List α) : DecidableRel (ltOf p) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem ltOf.mem_left (h : ltOf p a b) : a ∈ p := h.1

theorem ltOf.mem_right (h : ltOf p a b) : b ∈ p := h.2.1

instance (p : List α) : IsStrictOrder α (ltOf p) where
  irrefl _ h := Nat.lt_irrefl _ h.2.2
  trans _ _ _ hab hbc := ⟨hab.1, hbc.2.1, Nat.lt_trans hab.2.2 hbc.2.2⟩

theorem ltOf_irrefl (p : List α) (a : α) : ¬ ltOf p a a := fun h => Nat.lt_irrefl _ h.2.2

theorem ltOf_trans {c : α} (hab : ltOf p a b) (hbc : ltOf p b c) : ltOf p a c :=
  ⟨hab.1, hbc.2.1, Nat.lt_trans hab.2.2 hbc.2.2⟩

theorem ltOf_asymm (hab : ltOf p a b) : ¬ ltOf p b a :=
  fun hba => ltOf_irrefl p a (ltOf_trans hab hba)

/-- Two different elements of a list are comparable. -/
theorem ltOf_total (ha : a ∈ p) (hb : b ∈ p) (hne : a ≠ b) : ltOf p a b ∨ ltOf p b a := by
  rcases Nat.lt_trichotomy (p.idxOf a) (p.idxOf b) with h | h | h
  · exact Or.inl ⟨ha, hb, h⟩
  · exact absurd ((List.idxOf_inj ha).mp h) hne
  · exact Or.inr ⟨hb, ha, h⟩

/-- The position order is acyclic. -/
theorem acyclic_ltOf (p : List α) : Relation.Acyclic (ltOf p) :=
  acyclic_of_le_strictOrder (s := ltOf p) le_rfl

theorem idxOf_append_cons_self (ht : t ∉ p₁) : (p₁ ++ t :: p₂).idxOf t = p₁.length := by
  rw [List.idxOf_append_of_notMem ht, List.idxOf_cons_self, Nat.add_zero]

/-- The elements before the position of `t`. -/
theorem ltOf_append_cons_left (ht : t ∉ p₁) : ltOf (p₁ ++ t :: p₂) a t ↔ a ∈ p₁ := by
  constructor
  · rintro ⟨-, -, h⟩
    by_contra ha
    rw [idxOf_append_cons_self ht, List.idxOf_append_of_notMem ha] at h
    omega
  · intro ha
    refine ⟨List.mem_append_left _ ha, by simp, ?_⟩
    rw [idxOf_append_cons_self ht, List.idxOf_append_of_mem ha]
    exact List.idxOf_lt_length_of_mem ha

/-- The elements after the position of `t`, in a list with no duplicate. -/
theorem ltOf_append_cons_right (hnd : (p₁ ++ t :: p₂).Nodup) :
    ltOf (p₁ ++ t :: p₂) t b ↔ b ∈ p₂ := by
  obtain ⟨-, h₂, h₃⟩ := List.nodup_append.mp hnd
  obtain ⟨htp₂, -⟩ := List.nodup_cons.mp h₂
  have ht : t ∉ p₁ := fun h => h₃ t h t List.mem_cons_self rfl
  constructor
  · rintro ⟨-, hb, h⟩
    rw [idxOf_append_cons_self ht] at h
    rcases List.mem_append.mp hb with hb | hb
    · rw [List.idxOf_append_of_mem hb] at h
      exact absurd (List.idxOf_lt_length_of_mem hb) (by omega)
    · rcases List.mem_cons.mp hb with rfl | hb
      · rw [idxOf_append_cons_self ht] at h
        exact absurd h (Nat.lt_irrefl _)
      · exact hb
  · intro hb
    have hb₁ : b ∉ p₁ := fun h => h₃ b h b (List.mem_cons_of_mem _ hb) rfl
    have hbt : t ≠ b := fun e => htp₂ (e ▸ hb)
    refine ⟨by simp, by simp [hb], ?_⟩
    rw [idxOf_append_cons_self ht, List.idxOf_append_of_notMem hb₁, List.idxOf_cons_ne _ hbt]
    omega

omit [DecidableEq α] in
/-- In a list with no duplicate, the element `t` is not before its position. -/
theorem notMem_left_of_nodup (hnd : (p₁ ++ t :: p₂).Nodup) : t ∉ p₁ := by
  obtain ⟨-, -, h₃⟩ := List.nodup_append.mp hnd
  exact fun h => h₃ t h t List.mem_cons_self rfl

/-- A relation that holds for each ordered pair of positions holds for the position order. -/
theorem List.Pairwise.of_ltOf {r : α → α → Prop} (hp : p.Pairwise r) (h : ltOf p a b) :
    r a b := by
  obtain ⟨ha, hb, hlt⟩ := h
  have hia := List.idxOf_lt_length_of_mem ha
  have hib := List.idxOf_lt_length_of_mem hb
  simpa [List.getElem_idxOf] using List.pairwise_iff_getElem.mp hp _ _ hia hib hlt

/-- On a sorted list, the position order is the order. -/
theorem ltOf_iff_of_pairwise {co : α → α → Prop} [IsStrictOrder α co] (hp : p.Pairwise co)
    (ha : a ∈ p) (hb : b ∈ p) : ltOf p a b ↔ co a b := by
  refine ⟨fun h => List.Pairwise.of_ltOf hp h, fun h => ?_⟩
  have hne : a ≠ b := fun e => Std.Irrefl.irrefl (r := co) b (e ▸ h)
  rcases ltOf_total ha hb hne with h' | h'
  · exact h'
  · exact absurd (IsTrans.trans a b a h (List.Pairwise.of_ltOf hp h')) (Std.Irrefl.irrefl a)

omit [DecidableEq α] in
/-- Each list with no duplicate has a permutation that a strict total order sorts. -/
theorem exists_perm_pairwise (co : α → α → Prop) [IsStrictTotalOrder α co] (l : List α)
    (hnd : l.Nodup) : ∃ p : List α, p.Perm l ∧ p.Pairwise co := by
  classical
  let r : α → α → Prop := fun a b => co a b ∨ a = b
  have htot : Std.Total r := ⟨fun a b => by
    by_cases hab : co a b
    · exact Or.inl (Or.inl hab)
    · by_cases hba : co b a
      · exact Or.inr (Or.inl hba)
      · exact Or.inl (Or.inr (Std.Trichotomous.trichotomous a b hab hba))⟩
  have htr : IsTrans α r := ⟨fun a b c hab hbc => by
    rcases hab with hab | rfl
    · rcases hbc with hbc | rfl
      · exact Or.inl (IsTrans.trans a b c hab hbc)
      · exact Or.inl hab
    · exact hbc⟩
  refine ⟨l.insertionSort r, List.perm_insertionSort r l, ?_⟩
  have h₁ := List.pairwise_insertionSort r l
  have h₂ : (l.insertionSort r).Nodup := (List.perm_insertionSort r l).nodup_iff.mpr hnd
  exact (h₁.and h₂).imp fun h => h.1.resolve_right h.2

end IsolationMonitoring

namespace IsolationMonitoring

variable {α : Type*} [DecidableEq α] {r : List α} {a b n : α}

/-- A new first element does not change the position order of the other elements. -/
theorem ltOf_cons_of_ltOf (hn : n ∉ r) (h : ltOf r a b) : ltOf (n :: r) a b := by
  obtain ⟨ha, hb, hlt⟩ := h
  have han : n ≠ a := fun e => hn (e ▸ ha)
  have hbn : n ≠ b := fun e => hn (e ▸ hb)
  refine ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, ?_⟩
  rw [List.idxOf_cons_ne _ han, List.idxOf_cons_ne _ hbn]
  exact Nat.succ_lt_succ hlt

/-- The first element is before each other element. -/
theorem ltOf_cons_self (hn : n ∉ r) (hb : b ∈ r) : ltOf (n :: r) n b := by
  have hbn : n ≠ b := fun e => hn (e ▸ hb)
  refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ hb, ?_⟩
  rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hbn]
  exact Nat.succ_pos _

/-- The position order of a list with a new last element `t`. The element `t` is not in the list
`p`. -/
theorem ltOf_concat {p : List α} {a b t : α} (ht : t ∉ p) :
    ltOf (p ++ [t]) a b ↔ ltOf p a b ∨ a ∈ p ∧ b = t := by
  by_cases hb : b = t
  · subst hb
    rw [ltOf_append_cons_left ht]
    exact ⟨fun h => Or.inr ⟨h, rfl⟩, fun h => h.elim ltOf.mem_left And.left⟩
  · constructor
    · rintro ⟨h₁, h₂, h₃⟩
      have hbp : b ∈ p := (List.mem_append.mp h₂).resolve_right (by simp [hb])
      have hap : a ∈ p := by
        by_contra ha
        have hat : a = t := by simpa [ha] using h₁
        rw [hat, idxOf_append_cons_self ht, List.idxOf_append_of_mem hbp] at h₃
        exact absurd (List.idxOf_lt_length_of_mem hbp) (by omega)
      rw [List.idxOf_append_of_mem hap, List.idxOf_append_of_mem hbp] at h₃
      exact Or.inl ⟨hap, hbp, h₃⟩
    · rintro (⟨h₁, h₂, h₃⟩ | ⟨-, h⟩)
      · refine ⟨List.mem_append_left _ h₁, List.mem_append_left _ h₂, ?_⟩
        rw [List.idxOf_append_of_mem h₁, List.idxOf_append_of_mem h₂]
        exact h₃
      · exact absurd h hb

end IsolationMonitoring
