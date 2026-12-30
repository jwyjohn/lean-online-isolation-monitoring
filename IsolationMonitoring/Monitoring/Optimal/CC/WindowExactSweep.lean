module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactSupport

/-!
# Share intermediate results of the CC response search

`Tree.sweep` sets some requests to present and changes the answers at the
leaves. `search` uses this operation to process one test at a time. If the
intermediate tree stays the same, one branch suffices. `search_eq` proves
equality with enumeration by `build`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Query

open ManyKeys

/-- Set the tests in `yes` to present. Apply `f` to each remaining response. -/
def Tree.sweep (yes : List Request) (f : Option Table → Option Table) : Tree → Tree
  | .result o => .result (f o)
  | .test e off on =>
    if e ∈ yes then on.sweep yes f
    else node e (off.sweep yes f) (on.sweep yes f)

/-- Looking up a response after a sweep includes the fixed tests. -/
theorem Tree.get_sweep (T : Tree) (yes : List Request) (f : Option Table → Option Table)
    (es : List Request) :
    (T.sweep yes f).get es = f (T.get (yes ++ es)) := by
  induction T with
  | result => rfl
  | test e off on ih jh =>
    by_cases h : e ∈ yes
    · simp only [sweep,h,ite_true,get,List.mem_append,true_or,jh]
    simp only [sweep,h,ite_false,get_node,get,List.mem_append,false_or,ih,jh]
    split <;> rfl

/-- For requests on untouched keys, expand each replaced row into its parents. -/
def earlierTests (a : Arrival ℕ ℕ) (es : List Request) :=
  (es.filter (before a)).flatMap (pull a.sid a.txn.extReads a.txn.writes)

/-- Interpret the remaining requests on a tree of intermediate answers.
The tree already accounts for the reads and writes of the arrival. -/
def finish (d : ℕ) (N : Finset Cell) (a : Arrival ℕ ℕ) (T : Tree) (es : List Request) :=
  (T.get (earlierTests a es)).bind fun B =>
    (applyRows (live N) B (es.filter fun e => !before a e)).map (part (free d N))

/-- For an untouched key, set the corresponding old tests to present.
For a written key, perform the request at the leaves of the tree. -/
def includeTest (N : Finset Cell) (a : Arrival ℕ ℕ) (T : Tree) (e : Request) :=
  if before a e then T.sweep (pull a.sid a.txn.extReads a.txn.writes e) id
  else T.sweep [] fun o => o.bind fun B => link (live N) B (lookup B e.1) e.2

private theorem finish_cons (d : ℕ) (N : Finset Cell) (a : Arrival ℕ ℕ)
    (T : Tree) (e : Request) : (fun es => finish d N a T (e :: es)) =
      finish d N a (includeTest N a T e) := by
  funext es
  cases h : before a e
  · simp [finish,earlierTests,h,includeTest,Tree.get_sweep,applyRows,Option.bind_assoc]
  simp [finish,earlierTests,h,includeTest,Tree.get_sweep]

/-- Compute the tree in order. Reuse a branch if adding its test has no effect
on the intermediate tree. -/
def search (d : ℕ) (N : Finset Cell) (a : Arrival ℕ ℕ) : List Request → Tree → Tree
  | [], T => .result ((T.get []).map (part (free d N)))
  | e :: es, T =>
    if T.get [] = none then .result none else
      let R := includeTest N a T e
      let off := search d N a es T
      if R = T then off else node e off (search d N a es R)

/-- Sharing intermediate results computes exactly the same tree as enumerating
the subsets of the list of tests. -/
theorem search_eq (d : ℕ) (N : Finset Cell) (a : Arrival ℕ ℕ)
    (xs : List Request) (T : Tree) :
    search d N a xs T = build xs (finish d N a T) := by
  have empty (T : Tree) : finish d N a T [] = (T.get []).map (part (free d N)) := by
    simp [finish,earlierTests,applyRows]
    cases T.get [] <;> rfl
  induction xs generalizing T with
  | nil => rw [search,build,empty]
  | cons e es ih =>
    rw [search,build,empty,finish_cons,← ih,← ih]
    simp only [Option.map_eq_none_iff]
    split
    · rfl
    split
    next h => simp [node,h]
    rfl

end IsolationMonitoring.Optimal.CC.Window.Query
