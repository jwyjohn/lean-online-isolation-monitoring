module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontExactProbes
public import IsolationMonitoring.Monitoring.Optimal.Size
public import IsolationMonitoring.Monitoring.Staleness.Serial
public import Mathlib.Data.List.FinRange

/-!
# Rows of values and a test for their order

In session 0 one transaction writes each row. After initialization it reads the preceding
row. List rows from newest to oldest, so that the projection to a key gives its
list of versions. Rows before a common row do not affect the updates after it.

On an input in `Admissible.updateStale d` that satisfies SI and does not use
session 1, two reads in session 1 test the order of two versions in the window.
This test separates old values from new values.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Optimal Relation OnlineChecker

variable {K V d i j k v b : ℕ} {l : List (Arrival ℕ ℕ)}

/-- Let an input in `Admissible.updateStale d` satisfy SI and leave session 1 unused.
In session 1 read versions of one key in the window at lags `j` and `i+1`, in that order.
The extension is admissible. It satisfies SI exactly when `i < j`. -/
theorem lag_probe (hl : Admissible.updateStale d l) (hs : ofTrace l ⊨ .si)
    (hf : ∀ c ∈ l, c.sid ≠ 1)
    (hb : ((versions l k).take d)[j]? = some b)
    (hv : ((versions l k).take d)[i+1]? = some v) :
    let w := [OnlineChecker.Probe.readProbe 1 k b, OnlineChecker.Probe.readProbe 1 k v]
    Admissible.updateStale d (l ++ w) ∧ (ofTrace (l ++ w) ⊨ .si ↔ i < j) := by
  have h := run_spec hl.1 hl.2
  cases he : (checker ℕ ℕ d).run l with
  | none => rw [he] at h; exact (h hs).elim
  | some σ =>
    rw [he] at h
    change Inv d l σ at h
    obtain ⟨ha,ht⟩ := h.read_version hl hf hb hv
    obtain ⟨p,hp⟩ := writer_of_get (get_version hv).2
    obtain ⟨x,hx⟩ := hp.newer (Nat.le_succ _)
    obtain ⟨y,hy⟩ := writer_of_get (get_version hb).2
    have hr : (Role.version k j).valid d = true := decide_eq_true (get_version hb).1
    refine ⟨ha,ht.trans ?_⟩
    rw [h.covers hx (List.getElem?_eq_some_iff.mp hv).1 hr]
    constructor
    · intro hn
      exact lt_of_not_ge fun hle => hn ⟨y,h.chains.path hx hy hle,hy⟩
    · rintro hij ⟨w,hw,hg⟩
      have hc := (h.chains hp).mpr ⟨i,rfl,hx⟩
      exact h.acyclic.irrefl x
        (TransGen.tail' (hw.trans (h.chains.path hg hp hij)) (Or.inl hc.rel))

namespace Rows

/-- One value for each key. -/
abbrev Row (K : ℕ) := Fin K → ℕ

/-- Read the previous row when it exists. -/
def inputs : Option (Row K) → List (ℕ × ℕ)
  | none => []
  | some x => (List.finRange K).map fun k => (k.val,x k)

/-- Read the preceding values and write the new row in session zero. -/
def put (x : Row K) (p : Option (Row K)) : Arrival ℕ ℕ :=
  ⟨0,⟨((inputs p).map fun e => .read e.1 e.2) ++
    (List.finRange K).map fun k => .write k.val (x k)⟩⟩

/-- Process rows from right to left. -/
def trace : List (Row K) → List (Arrival ℕ ℕ)
  | [] => []
  | x :: xs => trace xs ++ [put x xs.head?]

private theorem spec (x : Row K) (p : Option (Row K)) :
    (put x p).txn.IntConsistent ∧ (put x p).txn.extReads = inputs p ∧
    ∀ k, (put x p).txn.lastWrite k = if h : k < K then some (x ⟨k,h⟩) else none := by
  let w := fun i : Fin K => (Op.write i.val (x i) : Op ℕ ℕ)
  have aux (is : List (Fin K)) (f : ℕ → Option ℕ) :
      Txn.intConsAux f (is.map w) = true ∧ Txn.extReadsAux f (is.map w) = [] ∧
      ∀ k, Txn.bufAux f (is.map w) k =
        if h : k < K then (if (⟨k,h⟩ : Fin K) ∈ is then some (x ⟨k,h⟩) else f k) else f k := by
    induction is generalizing f with
    | nil => simp [Txn.intConsAux,Txn.extReadsAux,Txn.bufAux]
    | cons i is ih =>
      obtain ⟨h₁,h₂,h₃⟩ := ih (Function.update f i.val (some (x i)))
      refine ⟨h₁,h₂,fun k => ?_⟩
      rw [show (i :: is).map w = .write i.val (x i) :: is.map w from rfl, Txn.bufAux,h₃]
      by_cases hk : k = i.val
      · subst k
        simp
      · simp [hk,Fin.ext_iff]
  unfold put
  simp only [Txn.IntConsistent,Txn.extReads,Txn.lastWrite]
  induction inputs p with
  | nil =>
    obtain ⟨h₁,h₂,h₃⟩ := aux (List.finRange K) (fun _ => none)
    exact ⟨h₁,h₂,fun k => by simpa [w] using h₃ k⟩
  | cons e es ih => exact ⟨ih.1,congrArg (e :: ·) ih.2.1,ih.2.2⟩

/-- Project the rows to obtain all versions of the key, newest first. -/
theorem versions_trace (xs : List (Row K)) (k : Fin K) :
    versions (trace xs) k.val = xs.map (fun x => x k) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [trace,versions_concat,(spec x xs.head?).2.2,ih]

private theorem read_mem {xs : List (Row K)} {x : Row K}
    (hr : (k,v) ∈ (put x xs.head?).txn.extReads) :
    v ∈ (versions (trace xs) k).take 1 := by
  rw [(spec x xs.head?).2.1] at hr
  cases xs with
  | nil => contradiction
  | cons y ys =>
    obtain ⟨i,_,he⟩ := List.mem_map.mp hr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simp [versions_trace]

/-- If each key has distinct values below `V`, the trace has the given name
limits, has no blind overwrites and reads only the latest versions. -/
theorem within (xs : List (Row K))
    (hn : ∀ k : Fin K, (xs.map fun x => x k).Nodup)
    (hv : ∀ x ∈ xs, ∀ k, x k < V) :
    SI.Within 1 K V 1 (trace xs) := by
  induction xs with
  | nil => exact ⟨⟨Admissible.noBlindOverwrite_nil,fresh_nil _⟩,namesBelow_nil⟩
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons] at hn
    obtain ⟨⟨ha,hf⟩,hb⟩ := ih (fun k => (hn k).2) (fun y hy => hv y (List.mem_cons_of_mem _ hy))
    rw [trace]
    have hr := spec x xs.head?
    refine ⟨⟨Admissible.noBlindOverwrite_concat_iff.mpr ⟨ha,Admissible.writerFirst_concat_iff.mpr
      ⟨ha.1,?_,hr.1,?_⟩,?_⟩,fresh_concat.mpr ⟨hf,?_⟩⟩,namesBelow_concat.mpr
      ⟨hb,Nat.zero_lt_one,?_⟩⟩
    · refine differentiated_ofTrace_concat_iff.mpr ⟨ha.1.1,?_⟩
      intro c hc k v hw ht
      rw [hr.2.2] at ht
      split at ht
      · rename_i hk
        have hm := mem_versions.mpr ⟨c,hc,hw⟩
        rw [← Option.some.inj ht, versions_trace xs ⟨k,hk⟩] at hm
        exact (hn ⟨k,hk⟩).1 hm
      · contradiction
    · rintro ⟨k,v⟩ he
      exact writer?_ofTrace_isSome_iff.mpr (mem_versions.mp (List.mem_of_mem_take (read_mem he)))
    · intro k hk
      obtain ⟨v,he⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr hk)
      rw [hr.2.2] at he
      split at he
      · rename_i h
        rw [hr.2.1]
        cases xs with
        | nil => exact Or.inr (by simp [trace])
        | cons y ys =>
          exact Or.inl (List.mem_map.mpr ⟨(k,y ⟨k,h⟩),
            List.mem_map.mpr ⟨⟨k,h⟩,List.mem_finRange _,rfl⟩,rfl⟩)
      · contradiction
    · rintro ⟨k,v⟩ he
      exact read_mem he
    · intro o ho
      rcases List.mem_append.mp ho with he | he
      · cases xs with
        | nil => contradiction
        | cons y ys =>
          obtain ⟨_,hp,rfl⟩ := List.mem_map.mp he
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
          exact ⟨i.isLt,hv y (by simp) i⟩
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
        exact ⟨i.isLt,hv x List.mem_cons_self i⟩

/-- If two runs end in the same state after the same last row, then they still end
in the same state after the same additional rows. -/
theorem append_eq (C : OnlineChecker ℕ ℕ) (ys : List (Row K)) {xs zs : List (Row K)}
    {p : Row K} (he : C.run (trace (p :: xs)) = C.run (trace (p :: zs))) :
    C.run (trace (ys ++ p :: xs)) = C.run (trace (ys ++ p :: zs)) := by
  induction ys with
  | nil => exact he
  | cons y ys ih =>
    have eq : (ys ++ p :: xs).head? = (ys ++ p :: zs).head? := by cases ys <;> rfl
    simp only [List.cons_append,trace,eq]
    exact OnlineChecker.run_append_of_run_eq ih _

end Rows

end IsolationMonitoring.SI.Front
