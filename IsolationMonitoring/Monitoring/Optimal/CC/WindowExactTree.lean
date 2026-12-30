module

public import IsolationMonitoring.Foundations.FinsetSort
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactAdvance
public import Mathlib.Data.List.Sublists
public import Mathlib.Logic.Encodable.Basic

/-!
# A finite decision tree for CC requests

Each internal node tests membership of one request in the query set.
A leaf stores a response. `build` enumerates the subsets of a list of requests.
It skips the extensions of a failed query and contracts nodes with equal children.
`pack` orders the tests by fixed names. Rows that cannot change a response
do not affect the tree.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Query

open ManyKeys

/-- A finite table of responses with shared decisions on request membership. -/
inductive Tree where
  /-- Failure or the visible marks. -/
  | result (out : Option Table)
  /-- Test a request and use the first child for absence and the second for presence. -/
  | test (e : Request) (off on : Tree)

/-- Compare leaf responses or compare the request and both children of two test nodes. -/
def compareTrees : DecidableEq Tree
  | .result a, .result b => decidable_of_iff (a = b) (by simp only [Tree.result.injEq])
  | .test i x y, .test j z w =>
    let _ : Decidable (x = z) := compareTrees x z
    let _ : Decidable (y = w) := compareTrees y w
    decidable_of_iff (i = j ∧ x = z ∧ y = w) (by simp only [Tree.test.injEq])
  | .result _, .test .. => isFalse (by intro h; cases h)
  | .test .., .result _ => isFalse (by intro h; cases h)

/-- Decide tree equality by structural recursion. -/
instance instDecidableEqTree : DecidableEq Tree := compareTrees

/-- Look up the response to a list of requests. -/
def Tree.get (es : List Request) : Tree → Option Table
  | .result out => out
  | .test e off on => if e ∈ es then on.get es else off.get es

/-- All row indices in the tests and in the responses. -/
def Tree.rows : Tree → Finset Index
  | .result none => ∅
  | .result (some B) => B.image Prod.fst
  | .test e off on => insert e.1 (off.rows ∪ on.rows)

/-- Discard a test when its two branches agree. -/
def node (e : Request) (off on : Tree) :=
  if off = on then off else Tree.test e off on

/-- Enumerate subsets of the remaining requests. Stop at a failed response. -/
def build : List Request → (List Request → Option Table) → Tree
  | [], f => .result (f [])
  | e :: es, f =>
    if f [] = none then .result none else
      node e (build es f) (build es fun xs => f (e :: xs))

/-- Requests that read a live version without room, from live rows. -/
def Hidden (d : ℕ) (C : Finset Cell) (es : List Request) : Prop :=
  Legal (live C) es ∧ ∀ e ∈ es, last d C e = true

/-- The row test for a set of indices. -/
def atRows (U : Finset Index) (e : Request) : Bool := decide (e.1 ∈ U)

/-- Dropping requests from rows outside `U` preserves each hidden response. -/
def Supports (d : ℕ) (C : Finset Cell) (U : Finset Index)
    (f : List Request → Option Table) : Prop :=
  ∀ es, Hidden d C es → f es = f (es.filter (atRows U))

/-- The finite set of requests for live rows of `U` and sources without room. -/
def tests (d : ℕ) (C : Finset Cell) (U : Finset Index) :=
  (U.filter (fun i => keep (live C) i)) ×ˢ (live C \ free d C)

/-- Order the requests by their natural number codes. -/
def earlier (a b : Request) := Encodable.encode a ≤ Encodable.encode b

/-- Comparison of the request codes is decidable. -/
instance : DecidableRel earlier := fun _ _ => Nat.decLe _ _
/-- The order of request codes is transitive. -/
instance : IsTrans Request earlier := ⟨fun _ _ _ => Nat.le_trans⟩
/-- Equal codes identify equal requests. -/
instance : Std.Antisymm earlier :=
  ⟨fun _ _ h k => Encodable.encode_injective (Nat.le_antisymm h k)⟩
/-- Any two codes are comparable. -/
instance : Std.Total earlier := ⟨fun _ _ => Nat.le_total _ _⟩

/-- Sort a set of requests by code with structural insertion sort. -/
def sortRequests (s : Finset Request) : List Request := sortFinset earlier s

/-- The structural sort returns the same request list as `Finset.sort` by code. -/
theorem sortRequests_eq (s : Finset Request) : sortRequests s = s.sort earlier :=
  sortFinset_eq earlier s

/-- The finite tests in a fixed order. -/
def ordered (d : ℕ) (C : Finset Cell) (U : Finset Index) :=
  sortRequests (tests d C U)

/-- Build the tree in a fixed order. Stop at failures and remove tests with equal branches.
See `get_pack` for the conditions on lookup. -/
def pack (d : ℕ) (C : Finset Cell) (U : Finset Index) (f : List Request → Option Table) :=
  build (ordered d C U) f

variable {d : ℕ} {C : Finset Cell} {U V : Finset Index} {es fs xs : List Request}
  {f z : List Request → Option Table} {g : Graph} {B : Table} {r : Order}

/-- The tests and answers use only the rows in the tree. -/
theorem Tree.sound (T : Tree) (h : T.rows ⊆ U) (es : List Request) :
    T.get es = T.get (es.filter (atRows U)) ∧
      ∀ B, T.get es = some B → B.image Prod.fst ⊆ U := by
  induction T with
  | result o => cases o <;> simp_all [get,rows]
  | test e off on ih jh =>
    rw [rows,Finset.insert_subset_iff,Finset.union_subset_iff] at h
    simp only [get,List.mem_filter,atRows,decide_eq_true h.1,and_true]
    split
    · exact jh h.2.2
    exact ih h.2.1

/-- A request occurs in `ordered` exactly when it is legal, targets a version without
room and uses a row in `U`. -/
theorem mem_ordered {e : Request} :
    e ∈ ordered d C U ↔ keep (live C) e.1 = true ∧ e.2 ∈ live C ∧
      last d C e = true ∧ e.1 ∈ U := by
  simp only [ordered,sortRequests_eq,Finset.mem_sort,tests,Finset.mem_product,
    Finset.mem_filter,Finset.mem_sdiff,last,decide_eq_true_eq]
  tauto

/-- All the ordered tests are legal hidden requests. -/
theorem hidden_ordered (d : ℕ) (C : Finset Cell) (U : Finset Index) :
    Hidden d C (ordered d C U) :=
  ⟨fun _ m => ⟨(mem_ordered.mp m).1,(mem_ordered.mp m).2.1⟩,
    fun _ m => (mem_ordered.mp m).2.2.1⟩

/-- Any list that uses only these hidden requests is also legal. -/
theorem Hidden.sub (h : Hidden d C es) (hs : ∀ e ∈ fs, e ∈ es) : Hidden d C fs :=
  ⟨h.1.sub hs,fun e m => h.2 e (hs e m)⟩

/-- A node gives the selected response even when the test was discarded. -/
theorem get_node (e : Request) (off on : Tree) (es : List Request) :
    (node e off on).get es = if e ∈ es then on.get es else off.get es := by
  by_cases h : off = on
  · simp [node,h]
  simp [node,h,Tree.get]

private theorem get_build (xs es : List Request) (f : List Request → Option Table)
    (h : ∀ ys us, f ys = none → f (ys ++ us) = none) :
    (build xs f).get es = f (xs.filter fun e => decide (e ∈ es)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons e xs ih =>
    rw [build]
    split
    next hf => exact (h [] _ hf).symm
    rw [get_node,ih _ h,ih (fun ys => f (e::ys)) (fun ys us => h (e::ys) us)]
    by_cases m : e ∈ es <;> simp [m]

/-- The tree gives the exact response to every legal hidden list when `U`
supports the answers of a valid table. -/
theorem get_pack (h : Valid g (live C) r B) (hu : Supports d C U (answer d C B))
    (he : Hidden d C es) :
    (pack d C U (answer d C B)).get es = answer d C B es := by
  have fail (ys us) (hf : answer d C B ys = none) : answer d C B (ys ++ us) = none := by
    simp only [answer,Option.map_eq_none_iff] at hf
    rw [answer,apply_append,hf]
    rfl
  rw [pack,get_build _ _ _ fail,hu es he]
  apply congrArg (Option.map _)
  apply Query.congr h
  · exact (hidden_ordered d C U).1.sub fun _ m => (List.mem_filter.mp m).1
  · exact he.1.sub fun _ m => (List.mem_filter.mp m).1
  intro e
  simp only [List.mem_filter,mem_ordered,decide_eq_true_eq,atRows]
  by_cases m : e ∈ es
  · simp [m,(he.1 e m).1,(he.1 e m).2,he.2 e m]
  simp [m]

private theorem build_filter (p : Request → Bool)
    (h : ∀ ys, (∀ e ∈ ys, e ∈ xs) → f ys = z (ys.filter p)) :
    build xs f = build (xs.filter p) z := by
  induction xs generalizing f z with
  | nil => exact congrArg Tree.result (h [] (by simp))
  | cons e xs ih =>
    have a := ih (f := f) (z := z) fun ys hy =>
      h ys (fun a m => List.mem_cons_of_mem _ (hy a m))
    have b := ih (f := fun ys => f (e::ys))
      (z := fun ys => if p e then z (e::ys) else z ys) (by
        intro ys hy
        rw [h (e::ys) (List.forall_mem_cons.mpr
          ⟨List.mem_cons_self,fun a m => List.mem_cons_of_mem _ (hy a m)⟩)]
        simp [List.filter_cons,apply_ite z])
    have e0 : f [] = z [] := h [] (by simp)
    cases hp : p e with
    | true =>
      simp only [hp,ite_true] at b
      simp only [List.filter_cons_of_pos hp,build,e0,a,b]
    | false =>
      simp only [hp,Bool.false_eq_true,ite_false] at b
      rw [List.filter_cons_of_neg (by simp [hp]),build,e0,a,b]
      simp only [node,ite_true]
      split
      next he => cases xs.filter p <;> simp [build,he]
      rfl

private theorem more_rows (h : Supports d C U f) (hu : U ⊆ V) :
    pack d C V f = pack d C U f := by
  have eq : (ordered d C V).filter (atRows U) = ordered d C U := by
    simp only [ordered,sortRequests_eq]
    refine List.Perm.eq_of_pairwise' (r := earlier)
      ((Finset.pairwise_sort (tests d C V) earlier).filter _)
      (Finset.pairwise_sort (tests d C U) earlier) ?_
    apply (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).filter _) (Finset.sort_nodup _ _)).2
    intro e
    simp only [List.mem_filter,Finset.mem_sort,tests,Finset.mem_product,Finset.mem_filter,
      atRows,decide_eq_true_eq]
    by_cases hm : e.1 ∈ U
    · simp [hm,hu hm]
    simp [hm]
  unfold pack
  rw [← eq]
  exact build_filter _ fun ys hy => h ys ((hidden_ordered _ _ _).sub hy)

/-- If two response functions agree on all legal hidden requests, the trees
agree for any two finite sets of rows that support the respective functions. -/
theorem pack_eq (h : Supports d C U f) (hz : Supports d C V z)
    (he : ∀ es, Hidden d C es → f es = z es) :
    pack d C U f = pack d C V z := by
  rw [← more_rows h (Finset.subset_union_left (s₂ := V)),
    ← more_rows hz (Finset.subset_union_right (s₁ := U))]
  have eq := build_filter (xs := ordered d C (U ∪ V)) (f := f) (z := z) (fun _ => true)
    (fun ys hy => by simpa using he ys ((hidden_ordered _ _ _).sub hy))
  simpa [pack] using eq

/-- Agreement on all sublists of the tests gives the same tree. -/
theorem build_ext (h : ∀ ys, ys.Sublist xs → f ys = z ys) :
    build xs f = build xs z := by
  induction xs generalizing f z with
  | nil => rw [build,build,h [] (List.nil_sublist _)]
  | cons e xs ih =>
    have a := ih (f := f) (z := z) fun ys hy => h ys (List.sublist_cons_of_sublist _ hy)
    have b := ih (f := fun ys => f (e::ys)) (z := fun ys => z (e::ys))
      fun ys hy => h (e::ys) (.cons_cons _ hy)
    rw [build,build,a,b,h [] (List.nil_sublist _)]

/-- Agreement on the finite list of sublists of the joint tests suffices
for equality of the two trees. Each set of rows must support its responses. -/
theorem pack_eq_finite (h : Supports d C U f) (hz : Supports d C V z)
    (he : ∀ es ∈ (ordered d C (U ∪ V)).sublists, f es = z es) :
    pack d C U f = pack d C V z := by
  rw [← more_rows h (Finset.subset_union_left (s₂ := V)),
    ← more_rows hz (Finset.subset_union_right (s₁ := U))]
  exact build_ext fun _ hs => he _ (List.mem_sublists.mpr hs)

end IsolationMonitoring.Optimal.CC.Window.Query
