module

public import Mathlib.Data.Finset.Sort

/-!
# Structural sorting of a finite set

`sortList` exposes both steps of insertion sort for kernel evaluation.
`sortList_eq` gives the same list as `List.insertionSort` for each decidable relation.
For `sortFinset` the order must be total, transitive and antisymmetric.
`sortFinset_eq` gives the same list as `Finset.sort` for this order.
-/

@[expose] public section

namespace IsolationMonitoring

variable {α : Type*} (r : α → α → Prop) [DecidableRel r]

/-- Insert `a` before the first `b` with `r a b`, or at the end if there is no such `b`. -/
def insertInOrder (a : α) : List α → List α
  | [] => [a]
  | b :: xs => if r a b then a :: b :: xs else b :: insertInOrder a xs

/-- Insert the elements from right to left, starting with the empty list. -/
def sortList (xs : List α) : List α := xs.foldr (insertInOrder r) []

/-- For any decidable relation, `sortList` gives the same list as `List.insertionSort`. -/
theorem sortList_eq (xs : List α) : sortList r xs = xs.insertionSort r := by
  have ins (a : α) (ys : List α) : insertInOrder r a ys = List.orderedInsert r a ys := by
    induction ys with
    | nil => simp [insertInOrder]
    | cons b ys ih => simp only [insertInOrder, List.orderedInsert_cons, ih]
  induction xs with
  | nil => simp [sortList]
  | cons a xs ih =>
    rw [List.insertionSort_cons, ← ih, ← ins]
    rfl

variable [IsTrans α r] [Std.Antisymm r] [Std.Total r]

/-- Sort a finite set by insertion into a list. Equal sets give the same list. -/
def sortFinset (s : Finset α) : List α :=
  Quot.liftOn s.val (sortList r) fun xs ys h => by
    rw [sortList_eq, sortList_eq]
    exact ((List.perm_insertionSort r xs).trans
      (h.trans (List.perm_insertionSort r ys).symm)).eq_of_pairwise'
        (List.pairwise_insertionSort r xs) (List.pairwise_insertionSort r ys)

/-- For a total, transitive and antisymmetric order, `sortFinset` agrees with `Finset.sort`. -/
theorem sortFinset_eq (s : Finset α) : sortFinset r s = s.sort r := by
  unfold sortFinset Finset.sort
  generalize s.val = m
  exact Quot.inductionOn m fun xs =>
    (sortList_eq r xs).trans (List.mergeSort_eq_insertionSort r xs).symm

end IsolationMonitoring
