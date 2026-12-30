module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactSearch

/-!
# A CC checker that stores the responses to finite tests

`queryChecker` stores the window and a decision tree. A step computes each
new response from the old tree. At depths zero and one the state stays fixed.
On `Admissible.stale d`, `run_query` gives the state as a function of the CC
window state. This proves correctness. `usesBits_query` transfers each upper
bound and `tightBits_query` transfers each tight comparison on admissible classes.
The bit bounds count reachable states. The search can visit exponentially
many subsets of requests. The bounds do not limit its work space.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open OnlineChecker

namespace Query

/-- A successful state contains the window and the finite tree of responses. -/
structure Ledger where
  /-- The versions with their lags. -/
  cells : Finset Cell
  /-- The responses to requests for versions without room. -/
  tree : Tree

/-- Compare the sets of cells and the response trees separately. -/
instance instDecidableEqLedger : DecidableEq Ledger
  | ⟨c, t⟩, ⟨b, u⟩ => decidable_of_iff (c = b ∧ t = u) (by simp only [Ledger.mk.injEq])

/-- Compute the window and the response tree from a successful window state. -/
def record (d : ℕ) (σ : State) : Ledger :=
  ⟨σ.cells,pack d σ.cells (σ.paths.image Prod.fst) (answer d σ.cells σ.paths)⟩

/-- Test the arrival with the empty request list. On success compute the new tree. -/
def Ledger.step (q : Ledger) (d : ℕ) (a : Arrival ℕ ℕ) : Option Ledger :=
  let N := slide d q.cells a.txn
  let f := advance d q.cells (fun ys => q.tree.get ys) a
  if f [] = none then none else some ⟨N,rebuild d q.cells q.tree a⟩

variable {d : ℕ} {a : Arrival ℕ ℕ} {σ : State} {l : List (Arrival ℕ ℕ)}

private theorem update (hd : 2 ≤ d) (hw : Admissible.stale d (l ++ [a]))
    (hs : (windowChecker d).run l = some σ) {es : List Request}
    (he : Legal (live (slide d σ.cells a.txn)) es) :
    advance d σ.cells (fun ys => (record d σ).tree.get ys) a es =
      (σ.step d a).bind fun τ => answer d τ.cells τ.paths es := by
  obtain ⟨_,hg,hc,ht⟩ := Observe.graph hd (hw.of_prefix (List.prefix_append _ _)) hs
  have h := initial hg.live (hc.subset hg.run) ht
  obtain ⟨_,_,_,_,hr,hf⟩ := Projection.tracked hd hw hs
  have hp := legal_prior (C := σ.cells) (d := d) (a := a) ⟨slide_subset,hf,hr⟩ he
  have hh : Hidden d σ.cells ((prior a es).filter (last d σ.cells)) :=
    ⟨hp.sub fun _ m => (List.mem_filter.mp m).1,fun _ m => (List.mem_filter.mp m).2⟩
  rw [← advance_eq hd hw hs he]
  simp only [advance,resolve,record,get_pack h (support_answer _ _ _) hh]

/-- At depth at least two, a step on the recorded state computes the record
of the next window state on every extension in `Admissible.stale d`. -/
theorem step_record (hd : 2 ≤ d) (hw : Admissible.stale d (l ++ [a]))
    (hs : (windowChecker d).run l = some σ) :
    (record d σ).step d a = (σ.step d a).map (record d) := by
  have hu := update hd hw hs (es := []) (by simp [Legal])
  unfold Ledger.step
  dsimp only [record]
  dsimp only [record] at hu
  rw [hu,rebuild_eq]
  cases ht : σ.step d a with
  | none => rfl
  | some τ =>
    have hc : τ.cells = slide d σ.cells a.txn := by
      obtain ⟨B,_,rfl⟩ := Option.map_eq_some_iff.mp ht
      rfl
    have he := pack_eq (support_advance d σ.cells (record d σ).tree a)
      (f := advance d σ.cells (fun ys => (record d σ).tree.get ys) a)
      (V := τ.paths.image Prod.fst) (z := answer d τ.cells τ.paths)
      (by rw [← hc]; exact support_answer _ _ _) (by
        intro es hh
        rw [update hd hw hs hh.1,ht]
        rfl)
    simp only [Option.bind_some,answer,applyRows,Option.map_some,reduceCtorEq,ite_false]
    unfold record
    rw [← hc] at he ⊢
    exact congrArg some (congrArg (Ledger.mk _) he)

end Query

open Query

/-- The checker stores a response tree and the window.
On `Admissible.stale d`, a CC violation gives `none`.
At depths zero and one every arrival preserves the state. -/
def queryChecker (d : ℕ) : OnlineChecker ℕ ℕ where
  State := Option Ledger
  init := some (record d State.empty)
  step o a := if d ≤ 1 then o else o.bind fun q => q.step d a
  verdict o := o.isSome

/-- Compare the cells and the finite decision trees. -/
instance (d : ℕ) : DecidableEq (queryChecker d).State :=
  inferInstanceAs (DecidableEq (Option Ledger))

/-- On `Admissible.stale d` the query state is a function of the window state. -/
theorem run_query {d : ℕ} {l : List (Arrival ℕ ℕ)} (hw : Admissible.stale d l) :
    (queryChecker d).run l = ((windowChecker d).run l : Option State).map (record d) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [run_concat,run_concat,ih (hw.of_prefix (List.prefix_append _ _))]
    by_cases hd : d ≤ 1
    · simp [queryChecker,windowChecker,hd]
    cases hs : (windowChecker d).run l with
    | none => simp [queryChecker,windowChecker]
    | some σ =>
      simpa only [queryChecker,windowChecker,ite_eq_right hd,Option.map_some,
        Option.bind_some] using step_record (by omega) hw hs

/-- The query checker monitors CC on all of `Admissible.stale d`. -/
theorem monitors_query (d : ℕ) : (queryChecker d).Monitors .cc (Admissible.stale d) := by
  intro l hw
  rw [← monitors d l hw,verdictAfter,verdictAfter,run_query hw]
  cases (windowChecker d).run l <;> rfl

/-- Every window bit bound on a subclass of `Admissible.stale d` also holds
for the query checker on that subclass. -/
theorem usesBits_query {d b : ℕ} {P : List (Arrival ℕ ℕ) → Prop}
    (hp : ∀ l, P l → Admissible.stale d l) (hb : (windowChecker d).UsesBits P b) :
    (queryChecker d).UsesBits P b :=
  usesBits_of_window (C := queryChecker d) (Option.map (record d))
    (fun l hl => run_query (hp l hl)) hb

/-- Transfer a tight bound on reached states from the window checker to the query checker.
Each class must lie in `Admissible.stale d`. The lower bound for every correct CC checker
on that domain, the factor and the additive term stay the same. -/
theorem tightBits_query {ι : Type*} {d c c' : ℕ} {L : ι → ℕ}
    {P : ι → List (Arrival ℕ ℕ) → Prop}
    (h : (windowChecker d).TightBits .cc (Admissible.stale d) P L c c')
    (hp : ∀ i l, P i l → Admissible.stale d l) :
    (queryChecker d).TightBits .cc (Admissible.stale d) P L c c' :=
  ⟨fun i => usesBits_query (hp i) (h.1 i), h.2⟩

end IsolationMonitoring.Optimal.CC.Window
