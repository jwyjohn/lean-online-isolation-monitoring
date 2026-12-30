module

public import IsolationMonitoring.Monitoring.Optimal.Blind.Lag
public import IsolationMonitoring.Monitoring.Optimal.Blind.Wide

/-!
# Information retained by the lag tables

Keep `m` keys fixed at value 0 and change each of `q` other keys `n` times.
For each change, session 0 can read any subset of the fixed keys and the
preceding value. Each of `s` other sessions can read the preceding value.
The update and session tables retain all these choices, even at depth one.

This counts states of the lag checker itself. It does not give a lower bound
for other correct checkers. The construction has no separating probes.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind.Lag
namespace Choices

open History Staleness
open Wide (batch batch_write batch_ok)

variable {m s q n i j k : ℕ}

/-- Each changing key and index has `m+1` bits for session 0 and one bit for
each session from 1 through `s`. -/
abbrev Bits (m s q n : ℕ) :=
  Fin q → Fin n → (Fin (m+1) → Bool) × (Fin s → Bool)

variable {f g : Bits m s q n}

/-- The choices for key `m+j` and index `i`. Use false outside the index ranges. -/
def flags (f : Bits m s q n) (j i : ℕ) :=
  if hj : j < q then if hi : i < n then f ⟨j,hj⟩ ⟨i,hi⟩
    else (fun _ => false,fun _ => false) else (fun _ => false,fun _ => false)

/-- Session 0 initializes all keys below `m+q` to value 0. -/
def initial (m q : ℕ) : Arrival ℕ ℕ := ⟨0,batch [] (List.range (m+q)) 0 0⟩

/-- Session `t+1` reads value `i` of key `m+j` when its bit is true.
Otherwise its transaction is empty. -/
def reader (f : Bits m s q n) (j i : ℕ) (t : Fin s) : Arrival ℕ ℕ :=
  ⟨t.val+1,batch (if (flags f j i).2 t then [m+j] else []) [] i 0⟩

/-- Session 0 reads the selected keys below `m` at value 0 and writes `i+1`
at key `m+j`. The last bit selects a read of `i` at that key before the other reads. -/
def writer (f : Bits m s q n) (j i : ℕ) : Arrival ℕ ℕ :=
  let R := (List.range m).filter fun k =>
    if h : k < m then (flags f j i).1 ⟨k,by omega⟩ else false
  let T := batch R [m+j] 0 (i+1)
  ⟨0,if (flags f j i).1 (Fin.last m) then ⟨.read (m+j) i :: T.ops⟩ else T⟩

/-- Initialize the keys. For each changing key, each of the `n` steps has
the readers in sessions 1 through `s` followed by the writer in session 0. -/
def input (f : Bits m s q n) :=
  initial m q :: (List.range q).flatMap fun j => (List.range n).flatMap fun i =>
    ((List.finRange s).map (reader f j i)) ++ [writer f j i]

private theorem write (f : Bits m s q n) (j i k : ℕ) :
    (writer f j i).txn.lastWrite k = if k = m+j then some (i+1) else none := by
  unfold writer
  dsimp only
  split <;> exact (batch_write _ [m+j] 0 (i+1) k).trans (by simp)

private theorem writer_ok (f : Bits m s q n) (j i : ℕ) :
    (writer f j i).txn.IntConsistent := by
  unfold writer
  dsimp only
  split <;> exact (batch_ok _ [m+j] 0 (i+1)).1

private theorem read (f : Bits m s q n) (j i k v : ℕ) :
    (k,v) ∈ (writer f j i).txn.extReads ↔
      (k = m+j ∧ v = i ∧ (flags f j i).1 (Fin.last m) = true) ∨
      (∃ h : k < m, (flags f j i).1 ⟨k,by omega⟩ = true ∧ v = 0) := by
  let R := (List.range m).filter fun a =>
    if h : a < m then (flags f j i).1 ⟨a,by omega⟩ else false
  let T := batch R [m+j] 0 (i+1)
  have he : (writer f j i).txn.extReads =
      (if (flags f j i).1 (Fin.last m) then [(m+j,i)] else []) ++ T.extReads := by
    unfold writer
    dsimp only
    split <;> rfl
  rw [he,List.mem_append]
  apply or_congr
  · cases h : (flags f j i).1 (Fin.last m) <;> simp
  by_cases h : k < m <;> simp [T,(batch_ok _ _ _ _).2,R,h,eq_comm (a := 0)]

private theorem reader_read (f : Bits m s q n) (j i : ℕ) (t : Fin s) (k v : ℕ) :
    (k,v) ∈ (reader f j i t).txn.extReads ↔
      k = m+j ∧ v = i ∧ (flags f j i).2 t = true := by
  cases h : (flags f j i).2 t <;>
    simp [reader,h,(batch_ok _ _ _ _).2]

private theorem names (f : Bits m s q n) :
    NamesBelow (s+1) (m+q) (n+1) (input f) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | h
  · simp [initial,batch]
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  have := List.mem_range.mp hj
  have := List.mem_range.mp hi
  rcases List.mem_append.mp h with h | h
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    cases he : (flags f j i).2 t <;> simp [reader,batch,he]
    omega
  rw [List.mem_singleton.mp h]
  refine ⟨by simp [writer],fun o ho => ?_⟩
  have ht (R : List ℕ) (hr : ∀ k ∈ R, k < m)
      (h : o ∈ (batch R [m+j] 0 (i+1)).ops) : o.key < m+q ∧ o.val < n+1 := by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      have := hr _ hk
      simp
      omega
    simp at h
    rw [h]
    simp
    omega
  unfold writer at ho
  dsimp only at ho
  split at ho
  · rcases List.mem_cons.mp ho with rfl | ho
    · simp; omega
    exact ht _ (fun _ h => List.mem_range.mp (List.mem_filter.mp h).1) ho
  exact ht _ (fun _ h => List.mem_range.mp (List.mem_filter.mp h).1) ho

private def prefixRows (f : Bits m s q n) (j i : ℕ) :=
  let step := fun a b => ((List.finRange s).map (reader f a b)) ++ [writer f a b]
  (initial m q :: (List.range j).flatMap fun a => (List.range n).flatMap (step a)) ++
    (List.range i).flatMap (step j)

private theorem join (f : Bits m s q n) (j : ℕ) :
    prefixRows f (j+1) 0 = prefixRows f j n := by
  simp [prefixRows,List.range_succ]

private theorem step (f : Bits m s q n) (j i : ℕ) :
    prefixRows f j (i+1) =
      prefixRows f j i ++ (List.finRange s).map (reader f j i) ++ [writer f j i] := by
  simp [prefixRows,List.range_succ]

private def Good (m q j i : ℕ) (l : List (Arrival ℕ ℕ)) :=
  Admissible.stale 1 l ∧ (∀ k < m, versions l k = [0]) ∧
    (j < q → versions l (m+j) = (List.range (i+1)).reverse) ∧
    ∀ a > j, a < q → versions l (m+a) = [0]

private theorem add_readers {l : List (Arrival ℕ ℕ)} (h : Good m q j i l) (hj : j < q)
    (f : Bits m s q n) (ts : List (Fin s)) :
    Good m q j i (l ++ ts.map (reader f j i)) := by
  induction ts using List.reverseRecOn with
  | nil => simpa
  | append_singleton ts t ih =>
    obtain ⟨ha,hx,hv,hz⟩ := ih
    rw [List.map_append,List.map_singleton,← List.append_assoc]
    have hw (k) : (reader f j i t).txn.lastWrite k = none := by
      simp [reader,batch_write]
    refine ⟨Admissible.stale_iff.mpr ⟨differentiated_ofTrace_concat_iff.mpr
      ⟨ha.1.1,by simp [hw]⟩,intConsistent_ofTrace_concat_iff.mpr
      ⟨ha.1.2.1,(batch_ok _ _ _ _).1⟩,fresh_concat.mpr ⟨ha.2,?_⟩⟩,?_,?_,?_⟩
    · rintro ⟨k,v⟩ he
      obtain ⟨rfl,rfl,_⟩ := (reader_read _ _ _ _ _ _).mp he
      simp [hv hj,List.range_succ]
    · simpa [-List.append_assoc,versions_concat,hw] using hx
    · simpa [-List.append_assoc,versions_concat,hw] using hv
    · simpa [-List.append_assoc,versions_concat,hw] using hz

private theorem steps (f : Bits m s q n) (hj : j < q)
    (h : Good m q j 0 (prefixRows f j 0)) (i : ℕ) :
    Good m q j i (prefixRows f j i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [step]
    obtain ⟨ha,hx,hv,hz⟩ := add_readers ih hj f (List.finRange s)
    specialize hv hj
    refine ⟨Admissible.stale_iff.mpr ⟨differentiated_ofTrace_concat_iff.mpr
      ⟨ha.1.1,?_⟩,intConsistent_ofTrace_concat_iff.mpr ⟨ha.1.2.1,writer_ok f j i⟩,
      fresh_concat.mpr ⟨ha.2,?_⟩⟩,?_,?_,?_⟩
    · intro a ha k v he
      rw [write]
      split
      next h =>
        subst k
        have hh := mem_versions.mpr ⟨a,ha,he⟩
        rw [hv,List.mem_reverse,List.mem_range] at hh
        exact fun e => hh.ne (Option.some.inj e).symm
      simp
    · rintro ⟨k,v⟩ he
      rcases (read _ _ _ _ _).mp he with ⟨rfl,rfl,_⟩ | ⟨hk,_,rfl⟩
      · simp [hv,List.range_succ]
      simp [hx k hk]
    · intro k hk
      rw [versions_concat]
      simp [write,show k ≠ m+j by omega,hx k hk]
    · intro _
      rw [versions_concat,write,ite_eq_left rfl,hv]
      simp [List.range_succ]
    · intro a h₁ h₂
      rw [versions_concat]
      simp [write,show a ≠ j by omega,hz a h₁ h₂]

private theorem good (f : Bits m s q n) (hj : j ≤ q) : Good m q j 0 (prefixRows f j 0) := by
  induction j with
  | zero =>
    change Good m q 0 0 ([] ++ [initial m q])
    refine ⟨Admissible.stale_iff.mpr ⟨differentiated_ofTrace_concat_iff.mpr
      ⟨by decide,by simp⟩,
      intConsistent_ofTrace_concat_iff.mpr ⟨by decide,(batch_ok _ _ _ _).1⟩,
      OnlineChecker.fresh_of_extReads_eq_nil (by simp [initial,(batch_ok _ _ _ _).2])⟩,?_,?_,?_⟩
    · intro k hk
      simp [versions,initial,batch_write,show k < m+q by omega]
    · intro hq
      simp [versions,initial,batch_write,hq]
    · intro a _ ha
      simp [versions,initial,batch_write,ha]
  | succ j ih =>
    obtain ⟨ha,hx,_,hz⟩ := steps f hj (ih (by omega)) n
    rw [join]
    exact ⟨ha,hx,fun h => hz _ (by omega) h,fun a he => hz a (by omega)⟩

/-- For `m` fixed keys and `q` changing keys with `n` changes each, the input
in sessions 0 through `s` belongs to `stale 1`, has keys below `m+q` and values
below `n+1`, and satisfies SER. -/
theorem input_spec (f : Bits m s q n) :
    Admissible.stale 1 (input f) ∧ NamesBelow (s+1) (m+q) (n+1) (input f) ∧
      ofTrace (input f) ⊨ .ser := by
  have h : Admissible.stale 1 (input f) := by
    simpa [input,prefixRows] using (good f le_rfl).1
  exact ⟨h,names f,sat_of_fresh_one .ser h.1.1 h.2⟩

private theorem writes_eq (f g : Bits m s q n) :
    (input f).map (fun a => a.txn.writes) = (input g).map (fun a => a.txn.writes) := by
  have ws (j i : ℕ) : (writer f j i).txn.writes = (writer g j i).txn.writes := by
    ext
    rw [Txn.mem_writes,Txn.mem_writes,write,write]
  have rs (p : Bits m s q n) (j i : ℕ) (t : Fin s) : (reader p j i t).txn.writes = ∅ := by
    ext
    simp [Txn.mem_writes,reader,batch_write]
  simp only [input,List.map_cons,List.map_flatMap,List.map_append,List.map_map,
    Function.comp_def,rs,ws]

private theorem mem_input {a : Arrival ℕ ℕ} :
    a ∈ input f ↔ a = initial m q ∨ ∃ j < q, ∃ i < n,
      (∃ t, reader f j i t = a) ∨ a = writer f j i := by
  simp [input]

private abbrev state (I : Level) (f : Bits m s q n) : State :=
  (Blind.checker I).run (input f)

private theorem update (I : Level) (f : Bits m s q n) (hj : j < q) (hi : i < n)
    (x : Version) :
    (x,(m+j,i+1)) ∈ (state I f).update ↔ x ∈ (writer f j i).txn.extReads := by
  rw [state,(tracks_run I _).update]
  rw [exists_mem_ofTrace_iff (P := fun T => x ∈ T.extReads ∧ (m+j,i+1) ∈ T.writes)]
  constructor
  · rintro ⟨a,ha,hr,hw⟩
    rw [Txn.mem_writes] at hw
    rcases mem_input.mp ha with rfl | ⟨j',_,i',_,h⟩
    · simp [initial,(batch_ok _ _ _ _).2] at hr
    rcases h with ⟨t,rfl⟩ | rfl
    · simp [reader,batch_write] at hw
    simp [write] at hw
    obtain ⟨rfl,rfl⟩ := hw
    exact hr
  · exact fun hr => ⟨writer f j i,mem_input.mpr (.inr ⟨j,hj,i,hi,.inr rfl⟩),
      hr,Txn.mem_writes.mpr (by simp [write])⟩

private theorem seen (I : Level) (f : Bits m s q n) (hj : j < q) (hi : i < n) (t : Fin s) :
    (t.val+1,(m+j,i)) ∈ (state I f).seen ↔ (flags f j i).2 t = true := by
  rw [state,(tracks_run I _).seen]
  constructor
  · rintro ⟨u,hu,hs,hx⟩
    obtain ⟨a,ha,he,ht⟩ := exists_arrival_of_mem_ofTrace hu
    rw [ht] at hx
    rw [hs] at he
    rcases mem_input.mp ha with rfl | ⟨j',_,i',_,h⟩
    · simp [initial] at he
    rcases h with ⟨t',rfl⟩ | rfl
    · have eq : t' = t := Fin.ext (Nat.succ.inj he)
      subst t'
      rcases Finset.mem_union.mp hx with h | h
      · obtain ⟨h₁,rfl,h₂⟩ := (reader_read _ _ _ _ _ _).mp (List.mem_toFinset.mp h)
        rw [Nat.add_left_cancel h₁]
        exact h₂
      simp [Txn.mem_writes,reader,batch_write] at h
    simp [writer] at he
  · intro h
    have ha : reader f j i t ∈ input f :=
      mem_input.mpr (.inr ⟨j,hj,i,hi,.inl ⟨t,rfl⟩⟩)
    obtain ⟨u,hu,hs,he⟩ := exists_mem_ofTrace_of_mem ha
    refine ⟨u,hu,hs,?_⟩
    rw [he]
    exact Finset.mem_union_left _
      (List.mem_toFinset.mpr ((reader_read _ _ _ _ _ _).mpr ⟨rfl,rfl,h⟩))

private theorem recover (I : Level) (h : state I f = state I g) : f = g := by
  funext ⟨j,hj⟩ ⟨i,hi⟩
  have both (k v : ℕ) :
      (k,v) ∈ (writer f j i).txn.extReads ↔ (k,v) ∈ (writer g j i).txn.extReads := by
    rw [← update I f hj hi,← update I g hj hi,h]
  apply Prod.ext
  · funext ⟨k,hk⟩
    apply Bool.eq_iff_iff.mpr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt | rfl
    · simpa [read,show k ≠ m+j by omega,lt,flags,hj,hi] using both k 0
    simpa [read,flags,hj,hi,Fin.last] using both (k+j) i
  funext t
  apply Bool.eq_iff_iff.mpr
  have he : (flags f j i).2 t = true ↔ (flags g j i).2 t = true := by
    rw [← seen I f hj hi,← seen I g hj hi,h]
  simpa [flags,hj,hi] using he

/-- For any level parameter and positive depth, equal lag states after two
inputs with the same dimensions imply equal choices. The writers use session 0
and the other readers use sessions 1 through `s`. -/
theorem injective {d : ℕ} (I : Level) (hd : 1 ≤ d)
    (he : (checker d I).run (input f) = (checker d I).run (input g)) : f = g :=
  recover I (same_writes ((input_spec f).1.mono hd) ((input_spec g).1.mono hd)
    (writes_eq f g) he)

end Choices

/-- For any level parameter, `d ≥ 1`, `S ≥ 1`, `V ≥ 2` and `m+q ≤ K` with `q ≥ 1`,
each code of the lag checker on `stale d` with `NamesBelow S K V` needs at least
`q*(V-1)*(m+S)` bits. Session 0 writes the keys. Sessions 1 through `S-1` only read.
This bound is for this checker alone. It uses no probe. -/
theorem table_bits {d K V S m q b : ℕ} {I : Level} (hd : 1 ≤ d) (hs : 1 ≤ S)
    (hv : 2 ≤ V) (_hq : 1 ≤ q) (hk : m+q ≤ K)
    (hb : (checker d I).UsesBits (fun l => Admissible.stale d l ∧ NamesBelow S K V l) b) :
    q*(V-1)*(m+S) ≤ b := by
  let A := Choices.Bits m (S-1) q (V-1)
  have mem (f : A) : Admissible.stale d (Choices.input f) ∧ NamesBelow S K V (Choices.input f) :=
    ⟨(Choices.input_spec f).1.mono hd,(Choices.input_spec f).2.1.mono (by omega) hk (by omega)⟩
  obtain ⟨enc,henc⟩ := hb
  have inj : Function.Injective fun f : A => enc ((checker d I).run (Choices.input f)) :=
    fun f g h => Choices.injective I hd (henc _ _ (mem f) (mem g) h)
  have h := Fintype.card_le_of_injective _ inj
  simp only [A,Choices.Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,
    Fintype.card_bool,← Nat.pow_add,← Nat.pow_mul] at h
  rw [show m+1+(S-1) = m+S by omega] at h
  rw [Nat.mul_comm q,Nat.mul_assoc,Nat.mul_comm q,← Nat.mul_assoc,
    Nat.mul_comm (V-1)]
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp h

end IsolationMonitoring.Optimal.Blind.Lag
