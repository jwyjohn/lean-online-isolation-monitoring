module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactTree

/-!
# Finite sets of rows for CC queries

A request on an empty row has no effect. Applying requests cannot add a row.
A step on a tree uses at most its rows and the rows that the step replaces.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Query

open ManyKeys

variable {d : ℕ} {C : Finset Cell} {U : Finset Index} {L : Finset Version}
  {B D : Table} {i : Index} {x : Version} {es fs : List Request} {T : Tree}
  {a : Arrival ℕ ℕ}

private theorem row_mem (h : B.image Prod.fst ⊆ U) {m : Mark}
    (hm : (i,m) ∈ B) : i ∈ U := h (Finset.mem_image_of_mem _ hm)

private theorem link_rows (h : B.image Prod.fst ⊆ U)
    (hl : link L B (lookup B i) x = some D) : D.image Prod.fst ⊆ U := by
  unfold link at hl
  split at hl
  · contradiction
  cases hl
  intro j hj
  obtain ⟨⟨j,y,t⟩,hm,rfl⟩ := Finset.mem_image.mp hj
  rcases mem_spread.mp hm with hm | ⟨_,k,hk,_⟩
  · exact row_mem h hm
  exact row_mem h hk

private theorem result_rows (h : B.image Prod.fst ⊆ U)
    (hd : applyRows L B es = some D) : D.image Prod.fst ⊆ U := by
  induction es generalizing B with
  | nil => cases hd; exact h
  | cons e es ih =>
    rw [applyRows] at hd
    obtain ⟨_,hl,ht⟩ := Option.bind_eq_some_iff.mp hd
    exact ih (link_rows h hl) ht

private theorem empty_link (h : B.image Prod.fst ⊆ U) (hi : i ∉ U) :
    link L B (lookup B i) x = some B := by
  have hem : lookup B i = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    exact fun _ hm => hi (row_mem h (mem_lookup.mp hm))
  simp [hem,link,incoming,spread]

private theorem skip (h : B.image Prod.fst ⊆ U) (L : Finset Version) (es : List Request) :
    applyRows L B es = applyRows L B (es.filter (atRows U)) := by
  induction es generalizing B with
  | nil => rfl
  | cons e es ih =>
    by_cases he : e.1 ∈ U
    · rw [List.filter_cons_of_pos (show atRows U e = true from decide_eq_true he),
        applyRows,applyRows]
      exact Option.bind_congr fun _ hl => ih (link_rows h hl)
    rw [List.filter_cons_of_neg (by simp [atRows,he]),applyRows,empty_link h he]
    exact ih h

/-- The rows of a table support its hidden responses. -/
theorem support_answer (d : ℕ) (C : Finset Cell) (B : Table) :
    Supports d C (B.image Prod.fst) (answer d C B) := by
  intro es _
  unfold answer
  rw [← skip (Finset.Subset.refl _)]

private theorem filter_eq (he : es.filter (atRows U) = fs.filter (atRows U))
    (p : Request → Bool) :
    (es.filter p).filter (atRows U) = (fs.filter p).filter (atRows U) := by
  rw [List.filter_comm (atRows U) p es, List.filter_comm (atRows U) p fs, he]

private theorem resolve_skip (h : T.rows ⊆ U) (d : ℕ) (C : Finset Cell)
    (he : es.filter (atRows U) = fs.filter (atRows U)) :
    resolve d C (fun ys => T.get ys) es = resolve d C (fun ys => T.get ys) fs := by
  have ht : T.get (es.filter (last d C)) = T.get (fs.filter (last d C)) := by
    rw [(T.sound h _).1,filter_eq he,← (T.sound h _).1]
  unfold resolve
  dsimp only
  rw [ht]
  refine Option.bind_congr fun B hb => ?_
  have hu := (T.sound h _).2 B hb
  rw [skip hu,filter_eq he,← skip hu]

private theorem resolve_rows (h : T.rows ⊆ U)
    (hb : resolve d C (fun ys => T.get ys) es = some B) : B.image Prod.fst ⊆ U := by
  obtain ⟨_,ht,hb⟩ := Option.bind_eq_some_iff.mp hb
  exact result_rows ((T.sound h _).2 _ ht) hb

private theorem prior_skip (h : indices a.sid a.txn.writes ⊆ U) (es : List Request) :
    (prior a es).filter (atRows U) = (prior a (es.filter (atRows U))).filter (atRows U) := by
  simp only [prior,earlierTests,List.filter_append]
  apply congrArg
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases m : e.1 ∈ U
    · rw [List.filter_cons_of_pos (show atRows U e = true from decide_eq_true m)]
      cases hb : before a e <;> simp [hb,List.filter_append,ih]
    have hm : e.1 ∉ indices a.sid a.txn.writes := fun he => m (h he)
    have hn : atRows U e = false := by simp [atRows,m]
    cases hb : before a e <;> simp [hb,hn,pull,hm,ih]

private theorem store_rows (h : indices a.sid a.txn.writes ⊆ U)
    (hb : B.image Prod.fst ⊆ U) :
    (store B a.sid a.txn.extReads a.txn.writes L).image Prod.fst ⊆ U := by
  intro j hj
  obtain ⟨⟨i,y,t⟩,hm,rfl⟩ := Finset.mem_image.mp hj
  have hh := (mem_replaceRows.mp hm).2.2
  split at hh
  next hi => exact h hi
  exact row_mem hb hh

/-- The tree rows and the rows replaced by the arrival. -/
def nextRows (T : Tree) (a : Arrival ℕ ℕ) := T.rows ∪ indices a.sid a.txn.writes

/-- The rows in `nextRows` support every hidden response after a step on the tree. -/
theorem support_advance (d : ℕ) (C : Finset Cell) (T : Tree) (a : Arrival ℕ ℕ) :
    Supports d (slide d C a.txn) (nextRows T a)
      (advance d C (fun ys => T.get ys) a) := by
  intro es _
  have ht : T.rows ⊆ nextRows T a := Finset.subset_union_left
  have hi : indices a.sid a.txn.writes ⊆ nextRows T a := Finset.subset_union_right
  unfold advance
  dsimp only
  rw [← resolve_skip ht d C (prior_skip hi es)]
  refine Option.bind_congr fun B hb => ?_
  have hu := store_rows (L := live (slide d C a.txn)) hi (resolve_rows ht hb)
  rw [skip hu]
  simp only [List.filter_filter,Bool.and_comm]

end IsolationMonitoring.Optimal.CC.Window.Query
