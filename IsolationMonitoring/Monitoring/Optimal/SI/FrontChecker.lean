module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontEdges
public import Mathlib.Data.Finmap
public import Mathlib.Data.Finset.Prod

/-!
# The front checker for Snapshot Isolation

The input has no blind overwrite and has arrival staleness at most `d`.

* `Core.window` looks up the last `d` versions of a key in order, newest first.
* For a valid role, `Core.front` gives the least lag of a writer with a path to the role
  and a parent in the window. Only these writers can be children of stale versions
  that a later arrival reads.
* `Core.fork` tests if an arrival updates an old version with a child.
* `Core.cycle` tests if such a child reaches a predecessor of the arrival.
* `Core.update` builds two finite maps. `Core.window_update` and `Core.front_update`
  give the query results. `Core.ext` shows that these results determine the state.
* `checker` is the online checker. A violation gives the state `none`.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

variable {κ ν : Type}

/-- The nonempty windows and the minimum lags for paths to the roles. -/
structure Core (κ ν : Type) where
  /-- The newest value and the list of older values for each key with a window. -/
  windows : Finmap (fun _ : κ => ν × List ν)
  /-- One minimum lag per valid role and key with a path from a writer
  whose parent is in the window. -/
  lags : Finmap (fun _ : Role κ × κ => ℕ)

/-- Compare the windows and the maps of minimum lags of two states. -/
instance instDecidableEqCore [DecidableEq κ] [DecidableEq ν] : DecidableEq (Core κ ν)
  | ⟨w, l⟩, ⟨v, m⟩ =>
    decidable_of_iff (w = v ∧ l = m) (by simp only [Core.mk.injEq])

/-- The lag of a valid version role is below `d`. All other roles are valid. -/
def Role.valid (d : ℕ) : Role κ → Bool
  | .version _ j => decide (j < d)
  | _ => true

/-- The arrival belongs to its session and the newest version and reader groups of
each key that it writes. -/
def Role.isNew [DecidableEq κ] (a : Arrival κ ν) : Role κ → Bool
  | .last s => decide (s = a.sid)
  | .version k i => decide (a.txn.Writes k ∧ i = 0)
  | .readers k => decide (a.txn.Writes k)

namespace Core

/-- Before the first arrival, the windows and the fronts are empty. -/
def empty : Core κ ν := ⟨∅, ∅⟩

variable [DecidableEq κ]

/-- The last values of the key, newest first. A missing key has an empty window. -/
def window (σ : Core κ ν) (k : κ) : List ν :=
  match σ.windows.lookup k with
  | none => []
  | some (v, vs) => v :: vs

/-- For a valid role, the least lag `i` with `i + 2 ≤ d`, a parent in the window and
a path to that role, if any. -/
def front (σ : Core κ ν) (r : Role κ) (k : κ) : Option ℕ :=
  σ.lags.lookup (r, k)

/-- The two queries determine the finite maps. -/
@[ext] theorem ext {σ τ : Core κ ν} (hw : σ.window = τ.window) (hf : σ.front = τ.front) :
    σ = τ := by
  have ew : σ.windows = τ.windows := by
    apply Finmap.ext_lookup
    intro k
    have h := congrFun hw k
    unfold window at h
    rcases h₁ : σ.windows.lookup k with _ | ⟨v, vs⟩ <;>
      rcases h₂ : τ.windows.lookup k with _ | ⟨w, ws⟩ <;>
      simp [h₁, h₂] at h ⊢
    exact h
  have ef : σ.lags = τ.lags := Finmap.ext_lookup fun (r, k) => congrFun (congrFun hf r) k
  cases σ
  cases τ
  exact congrArg₂ Core.mk ew ef

/-- Test whether the stored minimum lag for this role and key is at most `i`. -/
def covers (σ : Core κ ν) (r : Role κ) (k : κ) (i : ℕ) : Bool :=
  match σ.front r k with
  | none => false
  | some j => decide (j ≤ i)

variable [DecidableEq ν]

/-- The keys and lags of the external reads that match a value in the window. -/
def reads (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) : List (κ × ℕ) :=
  ((a.txn.extReads ×ˢ List.range d).filter fun p =>
    decide ((σ.window p.1.1)[p.2]? = some p.1.2)).map fun p => (p.1.1, p.2)

/-- The keys and lags of the children of the stale versions that the arrival reads. -/
def children (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) : List (κ × ℕ) :=
  (σ.reads d a).filterMap fun (k, i) =>
    match i with
    | 0 => none
    | j + 1 => some (k, j)

/-- The arrival writes a key and reads a stale version of it. -/
def fork (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) : Bool :=
  (σ.children d a).any fun p => decide (a.txn.Writes p.1)

/-- A path reaches a predecessor by session order or by a write-read edge. -/
def direct (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) (k : κ) (i : ℕ) : Bool :=
  σ.covers (.last a.sid) k i ||
    (σ.reads d a).any fun p => σ.covers (.version p.1 p.2) k i

/-- Test for a path to a predecessor or a member of a reader group on a written key. -/
def incoming (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) (k : κ) (i : ℕ) : Bool :=
  σ.direct d a k i || a.txn.writeKeys.any fun u => σ.covers (.readers u) k i

/-- A child of a stale version reaches a predecessor of the arrival. -/
def cycle (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) : Bool :=
  (σ.children d a).any fun p => σ.direct d a p.1 p.2

/-- A path to an old role can also use an edge from a predecessor to a child. -/
def inherited (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) (k : κ) (i : ℕ) (r : Role κ) : Bool :=
  σ.covers r k i || (σ.direct d a k i &&
    (σ.children d a).any fun p => σ.covers r p.1 p.2)

/-- Test the paths from an old writer with a parent in the window to a valid role
after the step. The query uses the old lag of the writer. -/
def fromOld (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) (k : κ) (i : ℕ) : Role κ → Bool
  | .last s =>
    if s = a.sid then σ.incoming d a k i else σ.inherited d a k i (.last s)
  | .version u j =>
    if a.txn.Writes u then
      match j with
      | 0 => σ.incoming d a k i
      | j + 1 => σ.inherited d a k i (.version u j)
    else σ.inherited d a k i (.version u j)
  | .readers u =>
    if a.txn.Writes u then σ.incoming d a k i
    else σ.inherited d a k i (.readers u) ||
      (decide ((u, 0) ∈ σ.reads d a) && σ.direct d a k i)

/-- Test the paths from a writer with a parent in the new window to a valid role.
The query uses the new lag of the writer. -/
def path (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) (r : Role κ) (k : κ) (i : ℕ) : Bool :=
  if a.txn.Writes k then
    match i with
    | 0 => r.isNew a
    | j + 1 => σ.fromOld d a k j r
  else σ.fromOld d a k i r

/-- The new window for one key. -/
def nextWindow (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) (k : κ) : List ν :=
  ((a.txn.lastWrite k).toList ++ σ.window k).take d

/-- Search the new window for the first writer with a parent and a path to the role. -/
def nextFront (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) (r : Role κ) (k : κ) : Option ℕ :=
  if r.valid d then
    let n := (σ.nextWindow d a k).length
    (List.range (d - 1)).find? fun i => decide (i + 1 < n) && σ.path d a r k i
  else none

/-- Store each present value on the given finite set of indices. -/
def table {α β : Type} (s : Finset α) (f : α → Option β) : Finmap (fun _ : α => β) :=
  ⟨(s.sigma fun i => (f i).toFinset).val, by
    refine Multiset.nodup_keys.1 ((Finset.nodup _).map_on ?_)
    simp only [Finset.mem_val, Finset.mem_sigma, Option.mem_toFinset, Option.mem_def]
    rintro ⟨i, x⟩ ⟨_, hx⟩ ⟨j, y⟩ ⟨_, hy⟩ (rfl : i = j)
    simpa using hx.symm.trans hy⟩

/-- Each old role with an entry and each role that can acquire an entry at this step. -/
def roles (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) : Finset (Role κ) :=
  let writes := a.txn.writeKeys.toFinset
  let reads := ((σ.reads d a).map Prod.fst).toFinset
  let versions := (writes ×ˢ Finset.range d).image fun p => Role.version p.1 p.2
  insert (.last a.sid) (σ.lags.keys.image Prod.fst ∪ versions ∪ (writes ∪ reads).image .readers)

/-- Build the windows and lags from the old entries and the arrival. -/
def update (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) : Core κ ν :=
  let keys := σ.windows.keys ∪ a.txn.writeKeys.toFinset
  let windows := table keys fun k =>
    match σ.nextWindow d a k with
    | [] => none
    | v :: vs => some (v, vs)
  let lags := table (σ.roles d a ×ˢ keys) fun p => σ.nextFront d a p.1 p.2
  ⟨windows, lags⟩

/-- A fork or a cycle gives a violation. -/
def step (σ : Core κ ν) (d : ℕ) (a : Arrival κ ν) : Option (Core κ ν) :=
  if σ.fork d a || σ.cycle d a then none else some (σ.update d a)

/-- The table returns the given value on the index set and `none` elsewhere. -/
theorem lookup_table {α β : Type} [DecidableEq α] (s : Finset α) (f : α → Option β) (i : α) :
    (table s f).lookup i = if i ∈ s then f i else none := by
  apply Option.ext
  intro b
  split <;> simp [Finmap.lookup_eq_some_iff, table, *]

variable {σ : Core κ ν} {d : ℕ} {a : Arrival κ ν} {r : Role κ} {k : κ}

omit [DecidableEq ν] in
/-- A key without an old window or a new write has an empty new window. -/
theorem nextWindow_nil (h : k ∉ σ.windows.keys ∪ a.txn.writeKeys.toFinset) :
    σ.nextWindow d a k = [] := by
  rw [Finset.mem_union, Finmap.mem_keys, List.mem_toFinset, not_or] at h
  simp [nextWindow, window, Finmap.lookup_eq_none.mpr h.1, Txn.lastWrite_eq_none.mpr h.2]

/-- The new window contains the last write, if any, and then the previous values up to
the limit `d`. -/
theorem window_update : (σ.update d a).window k = σ.nextWindow d a k := by
  simp only [window, update, lookup_table]
  by_cases hk : k ∈ σ.windows.keys ∪ a.txn.writeKeys.toFinset
  · rw [ite_eq_left hk]
    cases σ.nextWindow d a k <;> rfl
  · rw [ite_eq_right hk, nextWindow_nil hk]

/-- The path test returns false for each valid role outside the candidate set. -/
theorem path_outside (hv : r.valid d = true) (hn : r ∉ σ.roles d a) (k : κ) (i : ℕ) :
    σ.path d a r k i = false := by
  simp only [roles, Finset.mem_insert, Finset.mem_union, not_or] at hn
  have hc (u : κ) (j : ℕ) : σ.covers r u j = false := by
    have he : σ.front r u = none := Finmap.lookup_eq_none.mpr fun h =>
      hn.2.1.1 (Finset.mem_image_of_mem Prod.fst (Finmap.mem_keys.mpr h))
    simp [covers, he]
  have hi (j : ℕ) : σ.inherited d a k j r = false := by simp [inherited, hc]
  have h : r.isNew a = false ∧ ∀ j, σ.fromOld d a k j r = false := by
    cases r with
    | last s =>
      have hs : s ≠ a.sid := fun e => hn.1 (congrArg Role.last e)
      simp [Role.isNew, fromOld, hs, hi]
    | version u j =>
      have hw : ¬ a.txn.Writes u := fun e =>
        hn.2.1.2 (Finset.mem_image.mpr ⟨(u, j), Finset.mk_mem_product
          (List.mem_toFinset.mpr e) (Finset.mem_range.mpr (of_decide_eq_true hv)), rfl⟩)
      simp [Role.isNew, fromOld, hw, hi]
    | readers u =>
      have hu : u ∉ a.txn.writeKeys.toFinset ∪ ((σ.reads d a).map Prod.fst).toFinset :=
        fun h => hn.2.2 (Finset.mem_image_of_mem Role.readers h)
      rw [Finset.mem_union, not_or, List.mem_toFinset, List.mem_toFinset] at hu
      have he : (u, 0) ∉ σ.reads d a := fun e => hu.2 (List.mem_map.mpr ⟨_, e, rfl⟩)
      simp [Role.isNew, fromOld, show ¬ a.txn.Writes u from hu.1, hi, he]
  cases i <;> simp [path, h.1, h.2]

/-- The finite map gives exactly the result of the search at each role and key. -/
theorem front_update : (σ.update d a).front r k = σ.nextFront d a r k := by
  simp only [front, update, lookup_table, Finset.mem_product]
  split
  · rfl
  · rename_i h
    symm
    cases he : σ.nextFront d a r k with
    | none => rfl
    | some i =>
      unfold nextFront at he
      split at he
      · rename_i hv
        dsimp only at he
        have ht := List.find?_some he
        obtain ⟨hi, hp⟩ := (Bool.and_eq_true _ _).mp ht
        apply False.elim
        apply h
        constructor
        · by_contra hn
          exact Bool.noConfusion ((path_outside hv hn k i).symm.trans hp)
        · by_contra hn
          simp [nextWindow_nil hn] at hi
      · contradiction

end Core

/-- The front checker for Snapshot Isolation with no blind overwrite and arrival
staleness `d`. -/
def checker (κ ν : Type) [DecidableEq κ] [DecidableEq ν] (d : ℕ) : OnlineChecker κ ν where
  State := Option (Core κ ν)
  init := some Core.empty
  step o a := o.bind fun σ => σ.step d a
  verdict o := o.isSome

/-- Decide equality of the two finite maps or the rejection state. -/
instance [DecidableEq κ] [DecidableEq ν] (d : ℕ) : DecidableEq (checker κ ν d).State :=
  inferInstanceAs (DecidableEq (Option (Core κ ν)))

end IsolationMonitoring.SI.Front
