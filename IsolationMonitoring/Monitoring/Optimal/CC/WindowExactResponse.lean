module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactStore

/-!
# Responses to requests for the oldest live versions

A response reports failure or the marks of sources that have room for a write.
On a valid table, `resolve` computes this result for legal requests from the
responses for versions without room. It moves those requests to the front.
The remaining requests use only the marks in the response.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Query

open ManyKeys
open Projection (Room parent_iff)

/-- The live versions of the window. -/
def live (C : Finset Cell) := C.image Prod.fst

/-- The sources that can stay live after a write of their own key. -/
def free (d : ℕ) (C : Finset Cell) := (live C).filter (Room d C)

/-- Retain the marks of sources in `A`, with no change of row indices. -/
def part (A : Finset Version) (B : Table) := B.filter fun p => p.2.1 ∈ A

/-- Apply the requests. Report a failure or the marks for the sources with room. -/
def answer (d : ℕ) (C : Finset Cell) (B : Table) (es : List Request) :=
  (applyRows (live C) B es).map (part (free d C))

/-- A request for a version without room. -/
def last (d : ℕ) (C : Finset Cell) (e : Request) := decide (e.2 ∉ free d C)

/-- Use the response for requests about versions without room first.
The other requests can then use that response. -/
def resolve (d : ℕ) (C : Finset Cell) (f : List Request → Option Table)
    (es : List Request) :=
  (f (es.filter (last d C))).bind fun B =>
    applyRows (live C) B (es.filter fun e => !last d C e)

variable {g : Graph} {r : Order} {B D : Table} {L A U W : Finset Version}
  {d s : ℕ} {C : Finset Cell} {i : Index} {t : Option ℕ} {x a : Version}
  {rs : List Version} {es : List Request}

/-- A mark survives precisely when its source belongs to the selected set. -/
theorem mem_part : (i,a,t) ∈ part A B ↔ (i,a,t) ∈ B ∧ a ∈ A := Finset.mem_filter

/-- A second restriction to fewer sources suffices by itself. -/
theorem part_part (h : A ⊆ U) : part A (part U B) = part A B := by
  ext ⟨i,a,t⟩
  rw [mem_part,mem_part,mem_part]
  exact ⟨fun m => ⟨m.1.1,m.2⟩,fun m => ⟨⟨m.1,h m.2⟩,m.2⟩⟩

private theorem part_link (hx : x ∈ A) :
    link L (part A B) (lookup (part A B) i) x =
      (link L B (lookup B i) x).map (part A) := by
  simp only [link,mem_lookup,mem_part,hx,and_true]
  split
  · rfl
  rw [Option.map_some]
  apply congrArg some
  ext ⟨j,b,u⟩
  simp only [mem_spread,mem_part,hx,and_true,incoming,Finset.mem_filter,mem_lookup]
  by_cases hb : b ∈ A <;> simp [hb]

/-- A list that reads only from `A` uses only the marks with sources in `A`. -/
theorem part_apply (he : ∀ e ∈ es, e.2 ∈ A) :
    applyRows L (part A B) es = (applyRows L B es).map (part A) := by
  induction es generalizing B with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨i,x⟩ := e
    rw [applyRows,applyRows,part_link (he _ List.mem_cons_self),
      Option.bind_map,Option.map_bind]
    exact Option.bind_congr fun _ _ => ih fun e m => he e (List.mem_cons_of_mem _ m)

private theorem parent_part :
    (a,t) ∈ parents (part A B) s rs ↔ (a,t) ∈ parents B s rs ∧ a ∈ A := by
  simp only [parent_iff,mem_part]
  by_cases h : a ∈ A <;> simp [h]

/-- For a valid table and update, the marks from `A` and the new versions
in the updated rows depend only on the old marks from `A`. -/
theorem part_store (h : Valid g L r B) (u : Update L U W rs) (s : ℕ) (A : Finset Version) :
    store (part A B) s rs W U = part (A ∪ W) (store B s rs W U) := by
  ext ⟨i,a,t⟩
  have hp : a ∈ (parents (part A B) s rs).image Prod.fst ↔
      a ∈ (parents B s rs).image Prod.fst ∧ a ∈ A := by
    constructor
    · intro m
      obtain ⟨⟨x,u⟩,hx,rfl⟩ := Finset.mem_image.mp m
      exact ⟨Finset.mem_image.mpr ⟨_,(parent_part.mp hx).1,rfl⟩,(parent_part.mp hx).2⟩
    rintro ⟨m,ha⟩
    obtain ⟨⟨x,u⟩,hx,rfl⟩ := Finset.mem_image.mp m
    exact Finset.mem_image.mpr ⟨_,parent_part.mpr ⟨hx,ha⟩,rfl⟩
  have ho (hw : a ∈ W) (i : Index) (t) : (i,a,t) ∉ B :=
    fun m => u.fresh _ ((h.tracks _ _ _).mp m).2.1 hw
  have hn (hw : a ∈ W) : (a,t) ∉ parents B s rs :=
    fun m => u.fresh _ ((h.tracks.parents u.live).mp m).1 hw
  rw [mem_part,store,store,mem_replaceRows,mem_replaceRows,Finset.mem_union]
  split
  · rw [mem_written,mem_written,parent_part,hp]
    by_cases hw : a ∈ W
    · simp [hw,hn hw]
    by_cases ha : a ∈ A <;> simp [ha,hw]
  · rw [mem_part]
    by_cases hw : a ∈ W
    · simp [ho hw i t]
    simp [hw,and_assoc]

/-- The responses on versions without room determine the response to every
legal list on a valid table. -/
theorem resolve_eq (h : Valid g (live C) r B) (he : Legal (live C) es) (d : ℕ) :
    resolve d C (answer d C B) es = answer d C B es := by
  unfold resolve
  rw [show answer d C B es = _ from congrArg (Option.map (part (free d C)))
    (apply_select h he (last d C))]
  unfold answer
  rw [Option.bind_map,Option.map_bind]
  apply Option.bind_congr
  intro D _
  exact part_apply fun e m => by simpa [last] using (List.mem_filter.mp m).2

end IsolationMonitoring.Optimal.CC.Window.Query
