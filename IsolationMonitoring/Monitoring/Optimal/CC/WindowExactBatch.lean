module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactOrder

/-!
# Requests for the parents of a CC transaction

A read uses the session row and the rows of all external reads.
`scan_eq` replaces the scan by requests for these rows. `apply_select`
moves any selected requests to the front of a legal list on a valid table.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Query

open ManyKeys

/-- A request for the session and for each version in the parent list. -/
def batch (s : ℕ) (rs : List Version) (x : Version) : List Request :=
  (.inl s,x) :: rs.map fun y => (.inr y,x)

/-- All requests for the reads, before the update of the rows. -/
def reads (s : ℕ) (rs : List Version) := rs.flatMap (batch s rs)

variable {g : Graph} {r : Order} {L : Finset Version} {B D : Table}
  {s : ℕ} {rs xs : List Version} {es fs : List Request} {x : Version}

/-- A list with only legal requests preserves validity on success. -/
theorem Valid.after (h : Valid g L r B) (hl : Legal L es) (he : applyRows L B es = some D) :
    ∃ q, Valid g L q D := by
  obtain ⟨q,hq,_⟩ := (spec h hl).1 _ he
  exact ⟨q,hq⟩

/-- The requests of a sublist of a legal list are legal. Membership suffices. -/
theorem Legal.sub (h : Legal L es) (hs : ∀ e ∈ fs, e ∈ es) : Legal L fs :=
  fun _ he => h _ (hs _ he)

/-- The concatenation of two legal lists is legal. -/
theorem Legal.append (h : Legal L es) (h' : Legal L fs) : Legal L (es ++ fs) :=
  fun _ he => (List.mem_append.mp he).elim (h _) (h' _)

/-- Two successive lists perform their requests in order. -/
theorem apply_append (L : Finset Version) (B : Table) (es fs : List Request) :
    applyRows L B (es ++ fs) = (applyRows L B es).bind (fun D => applyRows L D fs) := by
  induction es generalizing B with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨i,x⟩ := e
    simp only [List.cons_append,applyRows,Option.bind_assoc,ih]

/-- On a valid table, move the legal requests that pass a test to the front
of a legal list without changing the result. -/
theorem apply_select (h : Valid g L r B) (hl : Legal L es) (f : Request → Bool) :
    applyRows L B es = (applyRows L B (es.filter f)).bind
      (fun D => applyRows L D (es.filter fun e => !f e)) := by
  rw [← apply_append]
  have eq (e) : e ∈ es ↔ e ∈ es.filter f ++ es.filter (fun e => !f e) := by
    cases he : f e <;> simp [he]
  exact Query.congr h hl (hl.sub fun e => (eq e).mpr) eq

/-- A batch with live parents and a live read is legal. -/
theorem legal_batch (hr : ∀ z ∈ rs, z ∈ L) (s : ℕ) (hx : x ∈ L) :
    Legal L (batch s rs x) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨rfl,hx⟩
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
  exact ⟨decide_eq_true (hr _ hz),hx⟩

/-- If all the external reads are live, their requests are legal. -/
theorem legal_reads (hr : ∀ z ∈ rs, z ∈ L) (s : ℕ) : Legal L (reads s rs) := by
  intro e he
  obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp he
  exact legal_batch hr s (hr x hx) e hm

/-- On a valid table with live reads and a live target, a link with the union
of the parent rows gives the result of its batch of requests. -/
theorem apply_batch (h : Valid g L r B) (hr : ∀ z ∈ rs, z ∈ L)
    (s : ℕ) (hx : x ∈ L) :
    link L B (parents B s rs) x = applyRows L B (batch s rs x) := by
  obtain ⟨_,hg⟩ := h.inv
  have hp : g.parents s rs ⊆ g.vers := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact hg.sess_mem hy
    obtain ⟨_,_,he⟩ := Finset.mem_biUnion.mp hy
    exact (hg.past_mem he).2
  have eq (q) : Meets q (g.parents s rs) x ↔
      ∀ e ∈ batch s rs x, Meets q (frontier g e.1) e.2 := by
    simp only [batch,List.forall_mem_cons,List.forall_mem_map,frontier]
    constructor
    · intro h
      exact ⟨fun y hy => h y (Finset.mem_union_left _ hy),fun z hz y hy =>
        h y (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨z,List.mem_toFinset.mpr hz,hy⟩))⟩
    rintro ⟨a,b⟩ y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact a y hy
    obtain ⟨z,hz,he⟩ := Finset.mem_biUnion.mp hy
    exact b z (List.mem_toFinset.mp hz) y he
  exact (link_spec h hx hp (fun _ _ => h.tracks.parents hr) eq).elim
    (eq_of_spec h (legal_batch hr s hx))

private theorem scan_aux (h : Valid g L r B) (hr : ∀ z ∈ rs, z ∈ L)
    (s : ℕ) (hx : ∀ z ∈ xs, z ∈ L) :
    scan L s rs B xs = applyRows L B (xs.flatMap (batch s rs)) := by
  induction xs generalizing B r with
  | nil => rfl
  | cons z xs ih =>
    have hz := hx z List.mem_cons_self
    rw [List.flatMap_cons,apply_append,← apply_batch h hr s hz]
    simp only [scan,link]
    split
    · rfl
    next he =>
      rw [Option.bind_some]
      have e := apply_batch h hr s hz
      rw [link,ite_eq_right he] at e
      obtain ⟨q,hq⟩ := h.after (legal_batch hr s hz) e.symm
      exact ih hq fun y hy => hx y (List.mem_cons_of_mem z hy)

/-- On valid tables with live reads, the scan performs exactly the read requests. -/
theorem scan_eq (h : Valid g L r B) (hr : ∀ z ∈ rs, z ∈ L) (s : ℕ) :
    scan L s rs B rs = applyRows L B (reads s rs) :=
  scan_aux h hr s hr

end IsolationMonitoring.Optimal.CC.Window.Query
