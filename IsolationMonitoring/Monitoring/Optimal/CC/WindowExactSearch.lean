module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactSweep

/-!
# Update the query tree by a search with shared results

First set the tests for the reads of versions without room. For each remaining
response, perform the other reads and the write. The remaining requests on
untouched keys refer only to old versions without room. Thus `search` can
set their tests in the intermediate tree. `rebuild_eq` gives the same tree
as the full enumeration of the new responses.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Query

open ManyKeys

/-- Apply the reads and writes of the arrival to the whole tree. -/
def prepare (d : ℕ) (C : Finset Cell) (T : Tree) (a : Arrival ℕ ℕ) :=
  let rs := reads a.sid a.txn.extReads
  let save := fun D => store D a.sid a.txn.extReads a.txn.writes (live (slide d C a.txn))
  T.sweep (rs.filter (last d C)) fun o =>
    (o.bind fun B => applyRows (live C) B (rs.filter fun e => !last d C e)).map save

/-- Compute the new tree by shared search after preparation of the old tree. -/
def rebuild (d : ℕ) (C : Finset Cell) (T : Tree) (a : Arrival ℕ ℕ) :=
  let N := slide d C a.txn
  search d N a (ordered d N (nextRows T a)) (prepare d C T a)

variable {d : ℕ} {C : Finset Cell} {a : Arrival ℕ ℕ} {es : List Request}

private theorem earlier_last (he : Hidden d (slide d C a.txn) es) :
    ∀ e ∈ earlierTests a es, last d C e = true := by
  intro e m
  obtain ⟨f,m,hm⟩ := List.mem_flatMap.mp m
  obtain ⟨m,hu⟩ := List.mem_filter.mp m
  have untouched : ∀ z ∈ a.txn.writes, z.1 ≠ f.2.1 := of_decide_eq_true hu
  have hn : ¬ a.txn.Writes f.2.1 := by
    apply Txn.lastWrite_eq_none.mp
    cases h : a.txn.lastWrite f.2.1 with
    | none => rfl
    | some v => exact (untouched (f.2.1,v) (Txn.mem_writes.mpr h) rfl).elim
  have heq : e.2 = f.2 := by
    unfold pull at hm
    split at hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · rfl
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
      rfl
    exact congrArg Prod.snd (List.mem_singleton.mp hm)
  have hf : f.2 ∉ free d (slide d C a.txn) := of_decide_eq_true (he.2 f m)
  apply decide_eq_true
  rw [heq]
  exact fun h => hf (Finset.mem_filter.mpr
    ⟨(he.1 f m).2,(Shield.room_untouched hn).mpr (Finset.mem_filter.mp h).2⟩)

private theorem finish_prepare (he : Hidden d (slide d C a.txn) es) (T : Tree) :
    finish d (slide d C a.txn) a (prepare d C T a) es =
      advance d C (fun ys => T.get ys) a es := by
  have ho : (earlierTests a es).filter (last d C) = earlierTests a es :=
    List.filter_eq_self.mpr (earlier_last he)
  have hn : (earlierTests a es).filter (fun e => !last d C e) = [] :=
    List.filter_eq_nil_iff.mpr fun e m => by simp [earlier_last he e m]
  have eq : prior a es = reads a.sid a.txn.extReads ++ earlierTests a es := rfl
  simp only [finish,prepare,Tree.get_sweep,advance,resolve,eq,List.filter_append,ho,hn,
    List.append_nil,Option.bind_map,Function.comp_def]

/-- Shared search and full enumeration give equal trees for every window,
old tree and arrival. -/
theorem rebuild_eq (d : ℕ) (C : Finset Cell) (T : Tree) (a : Arrival ℕ ℕ) :
    rebuild d C T a = pack d (slide d C a.txn) (nextRows T a)
      (advance d C (fun ys => T.get ys) a) := by
  unfold rebuild
  dsimp only
  rw [search_eq]
  exact build_ext fun _ h => finish_prepare ((hidden_ordered _ _ _).sub fun _ m =>
    h.subset m) T

end IsolationMonitoring.Optimal.CC.Window.Query
