module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactResponse

/-!
# Update the responses after an arrival

For each legal request list on the new window, first process the reads of
the transaction and the requests on untouched keys. A response on the old window suffices.
Process the other requests after the write. Each such request reads a new
version or an old version that had room. `advance_eq` proves the update on
each admissible extension of a successful prefix at depth at least two.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Query

open ManyKeys
open Projection (Room)

/-- The request is on a key without a new last write. -/
def before (a : Arrival ℕ ℕ) (e : Request) : Bool :=
  decide (∀ z ∈ a.txn.writes, z.1 ≠ e.2.1)

private theorem before_ok {a : Arrival ℕ ℕ} {e : Request} (he : before a e = true) :
    Untouched a.txn.writes e.2 := by
  unfold Untouched
  exact of_decide_eq_true he

/-- For requests on untouched keys, expand each replaced row into its parents. -/
def earlierTests (a : Arrival ℕ ℕ) (es : List Request) :=
  (es.filter (before a)).flatMap (pull a.sid a.txn.extReads a.txn.writes)

/-- The requests evaluated on the window before the update of the rows. -/
def prior (a : Arrival ℕ ℕ) (es : List Request) :=
  reads a.sid a.txn.extReads ++ earlierTests a es

/-- The response after the arrival, from the responses before it.
A failed arrival or a failed request gives `none`. -/
def advance (d : ℕ) (C : Finset Cell) (f : List Request → Option Table)
    (a : Arrival ℕ ℕ) (es : List Request) : Option Table :=
  let N := slide d C a.txn
  (resolve d C f (prior a es)).bind fun B =>
    (applyRows (live N) (store B a.sid a.txn.extReads a.txn.writes (live N))
      (es.filter fun e => !before a e)).map (part (free d N))

variable {C : Finset Cell} {d : ℕ} {a : Arrival ℕ ℕ} {es : List Request}
  {x : Version} {B : Table} {σ : State} {l : List (Arrival ℕ ℕ)}

/-- The old requests are legal when the transaction reads live versions
and the new requests are legal on the new window. -/
theorem legal_prior (u : Update (live C) (live (slide d C a.txn)) a.txn.writes a.txn.extReads)
    (he : Legal (live (slide d C a.txn)) es) : Legal (live C) (prior a es) :=
  (legal_reads u.live a.sid).append (u.legal
    (he.sub fun _ m => (List.mem_filter.mp m).1)
    (fun _ m => before_ok (List.mem_filter.mp m).2) _)

private theorem touched (he : Legal (live (slide d C a.txn)) es) :
    ∀ e ∈ es.filter (fun e => !before a e), e.2 ∈ free d C ∪ a.txn.writes := by
  intro e m
  obtain ⟨hm,hb⟩ := List.mem_filter.mp m
  have hx := (he e hm).2
  refine Finset.mem_union.mpr (or_iff_not_imp_right.mpr fun hn => ?_)
  have ho := (Finset.mem_union.mp (slide_subset hx)).resolve_right hn
  refine Finset.mem_filter.mpr ⟨ho,by_contra fun hu => ?_⟩
  have h := Shield.untouched hx hn hu
  have ht : before a e = true := decide_eq_true fun z hz eq =>
    h (eq ▸ Txn.writes_of_lastWrite (Txn.mem_writes.mp hz))
  simp [ht] at hb

private theorem subset_free :
    free d (slide d C a.txn) ⊆ free d C ∪ a.txn.writes := by
  intro x hx
  obtain ⟨hx,hr⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_union.mpr (or_iff_not_imp_right.mpr fun hn => ?_)
  have ho := (Finset.mem_union.mp (slide_subset hx)).resolve_right hn
  refine Finset.mem_filter.mpr ⟨ho,by_contra fun hu => ?_⟩
  exact hu ((Shield.room_untouched (Shield.untouched hx hn hu)).mp hr)

private theorem after_store {g : Graph} {r : Order} {D : Table}
    (h : Valid g (live C) r B)
    (u : Update (live C) (live (slide d C a.txn)) a.txn.writes a.txn.extReads)
    (he : Legal (live (slide d C a.txn)) es)
    (hd : applyRows (live C) B (prior a es) = some D) :
    let N := live (slide d C a.txn)
    let act := es.filter fun e => !before a e
    let save := fun F => store F a.sid a.txn.extReads a.txn.writes N
    let out := part (free d (slide d C a.txn))
    (applyRows N (save (part (free d C) D)) act).map out =
      (applyRows N (save D) act).map out := by
  obtain ⟨_,hv⟩ := h.after (legal_prior u he) hd
  dsimp only
  rw [part_store hv u,part_apply (touched he),Option.map_map]
  exact congrArg (fun f => Option.map f _) (funext fun _ => part_part subset_free)

private theorem combine {g p : Graph} {r q : Order} {D : Table}
    (h : Valid g (live C) r B)
    (u : Update (live C) (live (slide d C a.txn)) a.txn.writes a.txn.extReads)
    (he : Legal (live (slide d C a.txn)) es)
    (hs : applyRows (live C) B (reads a.sid a.txn.extReads) = some D)
    (hn : Valid p (live (slide d C a.txn)) q
      (store D a.sid a.txn.extReads a.txn.writes (live (slide d C a.txn)))) :
    advance d C (answer d C B) a es = answer d (slide d C a.txn)
      (store D a.sid a.txn.extReads a.txn.writes (live (slide d C a.txn))) es := by
  obtain ⟨_,hv⟩ := h.after (legal_reads u.live a.sid) hs
  have hf : Legal (live (slide d C a.txn)) (es.filter (before a)) :=
    he.sub fun _ m => (List.mem_filter.mp m).1
  have ht : ∀ e ∈ es.filter (before a), Untouched a.txn.writes e.2 :=
    fun _ m => before_ok (List.mem_filter.mp m).2
  unfold advance
  dsimp only
  rw [resolve_eq h (legal_prior u he),answer,answer,apply_select hn he (before a),
    apply_store hv u hf ht,Option.map_bind,Option.bind_map,Option.bind_map]
  have hp : applyRows (live C) B (prior a es) = applyRows (live C) D (earlierTests a es) := by
    rw [prior,apply_append,hs,Option.bind_some]
  unfold earlierTests at hp
  rw [← hp]
  exact Option.bind_congr fun _ hd => after_store h u he hd

/-- At depth at least two, let the window run succeed on the prefix.
Let the extension by one arrival belong to `Admissible.stale d`.
The old responses determine the new response to each legal list on the new window.
The empty list tests success of the step. -/
theorem advance_eq (hd : 2 ≤ d) (hw : Admissible.stale d (l ++ [a]))
    (hs : (windowChecker d).run l = some σ)
    (he : Legal (live (slide d σ.cells a.txn)) es) :
    advance d σ.cells (answer d σ.cells σ.paths) a es =
      (σ.step d a).bind fun τ => answer d τ.cells τ.paths es := by
  have hl := hw.of_prefix (List.prefix_append _ _)
  obtain ⟨_,hg,hc,ht⟩ := Observe.graph hd hl hs
  have h := initial hg.live (hc.subset hg.run) ht
  obtain ⟨_,_,_,_,hr,hf⟩ := Projection.tracked hd hw hs
  have u : Update (live σ.cells) (live (slide d σ.cells a.txn)) a.txn.writes a.txn.extReads :=
    ⟨slide_subset,hf,hr⟩
  have step : σ.step d a =
      (applyRows (live σ.cells) σ.paths (reads a.sid a.txn.extReads)).map (σ.push d a) := by
    simp only [State.step,scan_eq h hr,live]
  rw [step]
  cases hs' : applyRows (live σ.cells) σ.paths (reads a.sid a.txn.extReads) with
  | none =>
    unfold advance
    dsimp only
    rw [resolve_eq h (legal_prior u he),answer,prior,apply_append,hs']
    rfl
  | some D =>
    have hn : (windowChecker d).run (l ++ [a]) = some (σ.push d a D) := by
      rw [OnlineChecker.run_concat,hs]
      change (if d ≤ 1 then some σ else σ.step d a) = _
      rw [ite_eq_right (by omega : ¬ d ≤ 1),step,hs']
      rfl
    obtain ⟨_,hp,hm,hq⟩ := Observe.graph hd hw hn
    exact combine h u he hs' (initial hp.live (hm.subset hp.run) hq)

end IsolationMonitoring.Optimal.CC.Window.Query
