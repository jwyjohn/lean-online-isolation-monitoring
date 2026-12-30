module

public import IsolationMonitoring.Monitoring.Optimal.Size
public import IsolationMonitoring.Monitoring.Optimal.CC.ManyProbes
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFutures
public import IsolationMonitoring.Monitoring.Staleness.Serial
public import IsolationMonitoring.Isolation.Hierarchy

/-!
# A sequence of gaps between writers

Session 0 writes keys 0, 1 and 2 in every transaction. Each transaction after
the first reads the preceding values of two keys. The third key can take an
extra write between the two transactions. The sequence of these keys encodes
one bit per gap. Consecutive gaps have different keys.

The first and last transactions of the input also write key 3. A probe in session 1
reads the first value of key 3 at each step. If the probe is nonempty, its last
transaction also writes key 3.
The extension belongs to `stale 2`. For a matching probe a serial order exists.
At SI the conflict rule forces every probe write into the gap with its own index.
Thus a probe succeeds for SI or SER exactly when the bit vectors agree.

For a fixed length the inputs have the same version lists and thus the same
admissible continuations. The CC window checker takes one state on them.
Each SI or SER checker correct on the full admissible set distinguishes all
the bit vectors when the depth is at least two.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind.Slots

open History Staleness

variable {n i j k v : ℕ} {f g : Fin n → Bool}

/-- Choose one of the two keys in `{0,1,2}` different from `k` when `k < 3`.
The bit selects the larger key when it is true. -/
def select (k : ℕ) (b : Bool) : ℕ :=
  if b then (if k = 2 then 1 else 2) else (if k = 0 then 1 else 0)

/-- The key of gap `i`. Start with previous key 2. At index `i ≥ n` use a false bit. -/
def letter (f : Fin n → Bool) : ℕ → ℕ
  | 0 => select 2 (if h : 0 < n then f ⟨0,h⟩ else false)
  | i+1 => select (letter f i) (if h : i+1 < n then f ⟨i+1,h⟩ else false)

private theorem select_lt (k : ℕ) (b : Bool) : select k b < 3 := by
  unfold select
  split_ifs <;> omega

/-- Each gap has a key below three. -/
theorem letter_lt (f : Fin n → Bool) (i : ℕ) : letter f i < 3 := by
  cases i <;> rw [letter] <;> exact select_lt _ _

/-- Consecutive gaps have different keys. -/
theorem letter_ne (f : Fin n → Bool) (i : ℕ) : letter f i ≠ letter f (i+1) := by
  rw [letter]
  unfold select
  split_ifs <;> omega

/-- Agreement at the first `n` gaps implies equality of the bit vectors. -/
theorem letter_injective (h : ∀ i < n, letter f i = letter g i) : f = g := by
  have inj (a : ℕ) (x y : Bool) (he : select a x = select a y) : x = y := by
    cases x <;> cases y <;> simp [select] at * <;> split_ifs at he <;> omega
  funext ⟨i,hi⟩
  have he := h i hi
  cases i with
  | zero => rw [letter,letter,dite_eq_left hi,dite_eq_left hi] at he; exact inj _ _ _ he
  | succ i =>
    rw [letter,letter,h i (by omega),dite_eq_left hi,dite_eq_left hi] at he
    exact inj _ _ _ he

/-- Session 0 initializes the four keys to value 0. -/
def initial : Arrival ℕ ℕ :=
  ⟨0,⟨[.write 0 0,.write 1 0,.write 2 0,.write 3 0]⟩⟩

/-- Session 0 reads value `i` at the two other data keys and writes `i+1`
at all three. It also writes `i+1` at key 3 when `i+1 = n`. -/
def row (f : Fin n → Bool) (i : ℕ) : Arrival ℕ ℕ :=
  let reads := ([0,1,2].erase (letter f i)).map fun k => Op.read k i
  ⟨0,⟨reads ++ [.write 0 (i+1),.write 1 (i+1),.write 2 (i+1)] ++
    if i+1 = n then [.write 3 (i+1)] else []⟩⟩

/-- Session 1 reads value 0 at key 3 and writes `n+1+i` at gap key `i` of `g`.
It also writes `n+1+i` at key 3 when `i+1 = n`. -/
def put (g : Fin n → Bool) (i : ℕ) : Arrival ℕ ℕ :=
  ⟨1,⟨[.read 3 0,.write (letter g i) (n+1+i)] ++
    if i+1 = n then [.write 3 (n+1+i)] else []⟩⟩

/-- The initial transaction and `n` rows, all in session 0. -/
def input (f : Fin n → Bool) := initial :: (List.range n).map (row f)

/-- The `n` transactions of the probe in session 1. -/
def probe (g : Fin n → Bool) := (List.range n).map (put g)

private theorem letters (f : Fin n → Bool) (i : ℕ) :
    letter f i = 0 ∨ letter f i = 1 ∨ letter f i = 2 := by
  have := letter_lt f i
  omega

private theorem initial_write (k : ℕ) :
    initial.txn.lastWrite k = if k < 4 then some 0 else none := by
  by_cases h : k < 4
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  simp [initial,Txn.lastWrite,Txn.bufAux,h,show k ≠ 3 by omega,
    show k ≠ 2 by omega,show k ≠ 1 by omega,show k ≠ 0 by omega]

private theorem row_write (f : Fin n → Bool) (i k : ℕ) :
    (row f i).txn.lastWrite k = if k < 3 ∨ k = 3 ∧ i+1 = n then some (i+1) else none := by
  rcases letters f i with e | e | e <;> by_cases he : i+1 = n <;>
    simp [row,e,he,Txn.lastWrite,Txn.bufAux,Function.update_apply] <;>
    split_ifs <;> first | rfl | omega

private theorem row_read (f : Fin n → Bool) (i : ℕ) (x : ℕ × ℕ) :
    x ∈ (row f i).txn.extReads ↔ x.1 < 3 ∧ x.1 ≠ letter f i ∧ x.2 = i := by
  rcases x with ⟨k,v⟩
  rcases letters f i with e | e | e <;> by_cases he : i+1 = n <;>
    simp [row,e,he,Txn.extReads,Txn.extReadsAux] <;> omega

private theorem put_write (g : Fin n → Bool) (i k : ℕ) :
    (put g i).txn.lastWrite k =
      if k = letter g i ∨ k = 3 ∧ i+1 = n then some (n+1+i) else none := by
  by_cases he : i+1 = n <;> simp [put,he,Txn.lastWrite,Txn.bufAux,Function.update_apply]
  split_ifs <;> first | rfl | omega

private theorem put_read (g : Fin n → Bool) (i : ℕ) : (put g i).txn.extReads = [(3,0)] := by
  by_cases h : i+1 = n <;> simp [put,h,Txn.extReads,Txn.extReadsAux]

private def rows (f : Fin n → Bool) (p : ℕ) := initial :: (List.range p).map (row f)

private theorem rows_step (f : Fin n → Bool) (p : ℕ) :
    rows f (p+1) = rows f p ++ [row f p] := by simp [rows,List.range_succ]

private theorem rows_value {a : Arrival ℕ ℕ} (h : a ∈ rows f i)
    (he : a.txn.lastWrite k = some v) : v ≤ i := by
  rcases List.mem_cons.mp h with rfl | hm
  · rw [initial_write] at he
    split at he <;> simp_all
    omega
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  rw [row_write] at he
  split at he
  · exact Option.some.inj he ▸ List.mem_range.mp hp
  contradiction

private theorem rows_ok (f : Fin n → Bool) (i : ℕ) :
    (ofTrace (rows f i)).Differentiated ∧ (ofTrace (rows f i)).IntConsistent := by
  induction i with
  | zero =>
    change (ofTrace [initial]).Differentiated ∧ (ofTrace [initial]).IntConsistent
    decide
  | succ i ih =>
    rw [rows_step,differentiated_ofTrace_concat_iff,intConsistent_ofTrace_concat_iff]
    refine ⟨⟨ih.1,?_⟩,ih.2,?_⟩
    · intro a ha k v he
      have hv := rows_value ha he
      rw [row_write]
      split <;> simp
      omega
    · rcases letters f i with e | e | e <;> by_cases he : i+1 = n <;>
        simp [row,e,he,Txn.IntConsistent,Txn.intConsAux]

private theorem names (f : Fin n → Bool) : NamesBelow 1 4 (n+1) (input f) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | hm
  · simp [initial]
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  have h := List.mem_range.mp hi
  rcases letters f i with e | e | e <;> by_cases he : i+1 = n <;>
    simp [row,e,he] <;> omega

private def merge (f : Fin n → Bool) (b : Bool) (p : ℕ) :=
  initial :: (List.range p).flatMap fun i => (if b then [put f i] else []) ++ [row f i]

private theorem merge_step (f : Fin n → Bool) (b : Bool) (i : ℕ) :
    merge f b (i+1) = merge f b i ++ (if b then [put f i] else []) ++ [row f i] := by
  simp [merge,List.range_succ]

private theorem merge_false (f : Fin n → Bool) : merge f false n = input f := by
  simp [merge,input]
  generalize List.range n = l
  induction l <;> simp_all

private theorem merge_fresh (f : Fin n → Bool) (b : Bool) (hi : i ≤ n) :
    Fresh 1 (merge f b i) ∧
    (∀ k < 3, i ∈ (versions (merge f b i) k).take 1) ∧
    (i < n → versions (merge f b i) 3 = [0]) := by
  induction i with
  | zero =>
    change Fresh 1 [initial] ∧ (∀ k < 3, 0 ∈ (versions [initial] k).take 1) ∧
      (0 < n → versions [initial] 3 = [0])
    refine ⟨OnlineChecker.fresh_of_extReads_eq_nil (by decide),fun k hk => ?_,fun _ => rfl⟩
    simp [versions,initial_write,show k < 4 by omega]
  | succ i ih =>
    obtain ⟨hf,hl,hm⟩ := ih (by omega)
    specialize hm hi
    rw [merge_step]
    refine ⟨fresh_concat.mpr ⟨?_,?_⟩,?_,?_⟩
    · cases b
      · simpa
      · simp [fresh_concat,hf,put_read,hm]
    · intro x hx
      obtain ⟨hk,he,hv⟩ := (row_read _ _ _).mp hx
      have ht : (put f i).txn.lastWrite x.1 = none := by
        simp [put_write,he,show x.1 ≠ 3 by omega]
      cases b <;> simpa [versions_concat,ht,hv] using hl x.1 hk
    · intro k hk
      rw [versions_concat]
      simp [row_write,hk]
    · intro hlt
      have := letter_lt f i
      rw [versions_concat]
      cases b <;> simp [versions_concat,row_write,put_write,hm,ne_of_lt hlt,
        show 3 ≠ letter f i by omega]

private theorem marker (f : Fin n → Bool) :
    0 ∈ (versions (input f) 3).take 2 := by
  rw [← merge_false]
  cases n with
  | zero => exact List.mem_cons_self
  | succ p =>
    have h := (merge_fresh f false (i := p) (by omega)).2.2 (by omega)
    simp [merge_step,versions_concat,row_write,h]

/-- The counted input uses only session 0, four keys and values below `n+1`.
It belongs to `stale 1` and satisfies SER. -/
theorem input_spec (f : Fin n → Bool) :
    Admissible.stale 1 (input f) ∧ NamesBelow 1 4 (n+1) (input f) ∧
      ofTrace (input f) ⊨ .ser := by
  have hf : Fresh 1 (input f) := merge_false f ▸ (merge_fresh f false le_rfl).1
  have ho := rows_ok f n
  exact ⟨Admissible.stale_iff.mpr ⟨ho.1,ho.2,hf⟩,names f,sat_of_fresh_one .ser ho.1 hf⟩

private theorem extension (f g : Fin n → Bool) (hi : i ≤ n) :
    let p := input f ++ (List.range i).map (put g)
    Admissible.stale 2 p ∧ (i < n → 0 ∈ (versions p 3).take 2) := by
  induction i with
  | zero =>
    simp only [List.range_zero,List.map_nil,List.append_nil]
    exact ⟨(input_spec f).1.mono (by decide),fun _ => marker f⟩
  | succ i ih =>
    obtain ⟨ha,hm⟩ := ih (by omega)
    specialize hm hi
    simp only [List.range_succ,List.map_append,List.map_singleton,← List.append_assoc]
    rw [Admissible.stale_iff,differentiated_ofTrace_concat_iff,
      intConsistent_ofTrace_concat_iff,fresh_concat]
    refine ⟨⟨⟨ha.1.1,?_⟩,⟨ha.1.2.1,?_⟩,ha.2,?_⟩,?_⟩
    · intro a h k v he
      have hv : v < n+1+i := by
        rcases List.mem_append.mp h with h | h
        · have hv : v ≤ n := rows_value (f := f) h he
          omega
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
        have := List.mem_range.mp hj
        rw [put_write] at he
        split at he <;> simp_all only [Option.some.injEq,reduceCtorEq]
        omega
      rw [put_write]
      split <;> simp
      omega
    · by_cases he : i+1 = n <;> simp [put,he,Txn.IntConsistent,Txn.intConsAux]
    · simpa only [put_read,List.forall_mem_singleton] using hm
    · intro h
      have := letter_lt g i
      rw [versions_concat]
      simpa [put_write,ne_of_lt h,show 3 ≠ letter g i by omega] using hm

/-- For any two bit vectors of length `n`, the input in session 0 and the probe
in session 1 together belong to `stale 2`. -/
theorem stale_probe (f g : Fin n → Bool) : Admissible.stale 2 (input f ++ probe g) :=
  (extension f g le_rfl).1

private theorem merge_sessions (f : Fin n → Bool) (s p : ℕ) :
    ((rows f p ++ (List.range p).map (put f)).filter fun a => a.sid = s) =
      ((merge f true p).filter fun a => a.sid = s) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [rows_step,merge_step,List.range_succ,List.map_append,List.map_singleton]
    rw [List.filter_append] at ih
    simp only [List.filter_append,← ih]
    by_cases hs : s = 0
    · subst s
      have hz : (((List.range p).map (put f)).filter fun a => a.sid = 0) = [] := by
        simp [List.filter_map,Function.comp_def,put]
      simp [hz,put]
    · simp [row,Ne.symm hs]

/-- With matching vectors the extension satisfies SER. In the serial order
each write of session 1 precedes the corresponding row of session 0. -/
theorem sat_match (f : Fin n → Bool) : ofTrace (input f ++ probe f) ⊨ .ser := by
  have he (s) : (ofTrace (input f ++ probe f)).session s =
      (ofTrace (merge f true n)).session s := by
    rw [session_ofTrace,session_ofTrace]
    exact congrArg (List.map Arrival.txn) (merge_sessions f s n)
  have hd' : (ofTrace (merge f true n)).Differentiated :=
    Differentiated.of_le (fun s => by rw [he]) (stale_probe f f).1.1
  exact Sat.of_le (fun s => by rw [he]) hd'
    (sat_of_fresh_one .ser hd' (merge_fresh f true le_rfl).1)

private abbrev hist (f g : Fin n → Bool) := ofTrace (input f ++ probe g)
private abbrev R (i : ℕ) : TxnId := ⟨0,i⟩
private abbrev P (i : ℕ) : TxnId := ⟨1,i⟩

private theorem txn_zero (f g : Fin n → Bool) (hi : i ≤ n) :
    R i ∈ hist f g ∧
      (hist f g).txn (R i) = ((input f)[i]'(by simp [input]; omega)).txn := by
  apply txn_ofTrace_of_getElem?
  have h₁ : ((input f).filter fun a => a.sid = 0) = input f := by
    simp [input,initial,List.filter_map,Function.comp_def,row]
  have h₂ : ((probe g).filter fun a => a.sid = 0) = [] := by
    simp [probe,List.filter_map,Function.comp_def,put]
  rw [List.filter_append,h₁,h₂,List.append_nil]
  exact List.getElem?_eq_getElem _

private theorem txn_one (f g : Fin n → Bool) (hi : i < n) :
    P i ∈ hist f g ∧ (hist f g).txn (P i) = (put g i).txn := by
  apply txn_ofTrace_of_getElem?
  simp [input,probe,initial,List.filter_map,Function.comp_def,row,put,hi]

private theorem data (f g : Fin n → Bool) (hi : i ≤ n) (hk : k < 3) :
    ((hist f g).txn (R i)).lastWrite k = some i := by
  rw [(txn_zero f g hi).2]
  cases i with
  | zero => exact (initial_write k).trans (ite_eq_left (by omega))
  | succ i => simp [input,row_write,hk]

/-- In an SI commit order, let `z` read key `k` from `x` and write `k`.
If another writer `y` of `k` follows `x`, it cannot precede `z`. -/
theorem no_middle {H : History ℕ ℕ} {co : TxnId → TxnId → Prop}
    {x y z : TxnId} (hc : IsCommitOrder .si H.toAbs co) (hr : H.toAbs.wrK k x z)
    (hy : H.toAbs.Writes y k) (hz : H.toAbs.Writes z k) (ha : co x y) : ¬ co y z := by
  have := hc.strictTotal
  intro hb
  have hn : y ≠ x := fun e => Std.Irrefl.irrefl (r := co) x (e ▸ ha)
  obtain ⟨j,hj⟩ := List.getElem?_of_mem hr
  have back := hc.ax z j k x y hj hn hy (.inr ⟨y,k,.refl,hb,hy,hz⟩)
  exact Std.Irrefl.irrefl (r := co) x (IsTrans.trans _ _ _ ha back)

private theorem gap_key {co : TxnId → TxnId → Prop}
    (hc : IsCommitOrder .si (hist f g).toAbs co) (hi : i < n) (hj : j < n)
    (ha : co (R i) (P j)) (hb : co (P j) (R (i+1))) : letter f i = letter g j := by
  have hd := (stale_probe f g).1.1
  have hk := letter_lt g j
  by_contra hne
  have hr : (hist f g).toAbs.wrK (letter g j) (R i) (R (i+1)) := by
    refine mem_toAbs_reads.mpr ⟨i,?_,(writer?_eq_some_iff hd).mpr
      ⟨(txn_zero f g hi.le).1,data f g hi.le hk⟩⟩
    rw [(txn_zero f g hi).2]
    simp only [input,List.getElem_cons_succ,List.getElem_map,List.getElem_range]
    exact (row_read _ _ _).mpr ⟨hk,Ne.symm hne,rfl⟩
  apply no_middle hc hr _ _ ha hb
  · apply toAbs_writes_iff.mpr
    rw [(txn_one f g hj).2]
    apply Txn.writes_of_lastWrite (v := n+1+j)
    simp [put_write]
  · exact toAbs_writes_iff.mpr (Txn.writes_of_lastWrite (data f g hi hk))

private theorem starts {co : TxnId → TxnId → Prop}
    (hc : IsCommitOrder .si (hist f g).toAbs co) (hi : i < n) :
    (hist f g).toAbs.wrK 3 (R 0) (P i) ∧ co (R 0) (P i) := by
  suffices hr : (hist f g).toAbs.wrK 3 (R 0) (P i) from ⟨hr,hc.rel_le _ _ (.inr hr.wr)⟩
  obtain ⟨hm,he⟩ := txn_zero f g (Nat.zero_le _)
  refine mem_toAbs_reads.mpr ⟨0,?_,(writer?_eq_some_iff (stale_probe f g).1.1).mpr ⟨hm,?_⟩⟩
  · simp [(txn_one f g hi).2,put_read]
  · rw [he]
    rfl

private theorem ends {co : TxnId → TxnId → Prop}
    (hc : IsCommitOrder .si (hist f g).toAbs co) (hi : i+1 = n) :
    ¬ co (R n) (P i) := by
  subst n
  have h : co (R 0) (R (i+1)) :=
    hc.rel_le _ _ (.inl ⟨rfl,Nat.zero_lt_succ i,(txn_zero f g le_rfl).1⟩)
  apply no_middle hc (starts hc (Nat.lt_succ_self i)).1 _ _ h
  · apply toAbs_writes_iff.mpr
    rw [(txn_zero f g le_rfl).2]
    apply Txn.writes_of_lastWrite (v := i+1)
    simp [input,row_write]
  · apply toAbs_writes_iff.mpr
    rw [(txn_one f g (Nat.lt_succ_self i)).2]
    apply Txn.writes_of_lastWrite (v := i+1+1+i)
    simp [put_write]

/-- In an SI order, take indices `cut i` of session 0 and the first `n` transactions
of session 1. For positive `n`, let the first of these transactions follow `cut 0`
and let the last not follow `cut n`. Suppose that placing transaction `j` between
`cut i` and `cut (i+1)` implies `Q i j` for indices below `n`. If consecutive
transactions cannot both satisfy `Q` there, then `Q i i` holds at each index below `n`. -/
theorem forced {H : History ℕ ℕ} {co : TxnId → TxnId → Prop} {Q : ℕ → ℕ → Prop}
    (cut : ℕ → ℕ) (hc : IsCommitOrder .si H.toAbs co)
    (hp : ∀ j < n, (⟨1,j⟩ : TxnId) ∈ H)
    (first : 0 < n → co ⟨0,cut 0⟩ ⟨1,0⟩)
    (last : ∀ j, j+1 = n → ¬ co ⟨0,cut n⟩ ⟨1,j⟩)
    (gap : ∀ i < n, ∀ j < n, co ⟨0,cut i⟩ ⟨1,j⟩ →
      co ⟨1,j⟩ ⟨0,cut (i+1)⟩ → Q i j)
    (apart : ∀ i < n, ∀ j, j+1 < n → Q i j → ¬ Q i (j+1)) :
    ∀ i < n, Q i i := by
  have := hc.strictTotal
  let A (i : ℕ) := R (cut i)
  have advance (i j : ℕ) (hi : i < n) (hj : j+1 < n)
      (h : co (A i) (P j)) : co (A (i+1)) (P (j+1)) := by
    have he : co (P j) (P (j+1)) :=
      hc.rel_le _ _ (.inl ⟨rfl,Nat.lt_succ_self j,hp _ hj⟩)
    by_contra hn
    have hb : co (P (j+1)) (A (i+1)) := by
      by_contra h'
      exact (show P (j+1) ≠ A (i+1) by simp [P,A,R])
        (Std.Trichotomous.trichotomous _ _ h' hn)
    exact apart i hi j hj (gap i hi j (by omega) h (IsTrans.trans _ _ _ he hb))
      (gap i hi _ hj (IsTrans.trans _ _ _ h he) hb)
  have move (a b p : ℕ) (ha : a+p ≤ n) (hb : b+p < n) (h : co (A a) (P b)) :
      co (A (a+p)) (P (b+p)) := by
    induction p with
    | zero => exact h
    | succ p ih =>
      exact advance (a+p) (b+p) (by omega) hb (ih (by omega) (by omega))
  intro i hi
  have lo : co (A i) (P i) := by
    simpa using move 0 0 i (by omega) (by omega) (first (by omega))
  apply gap i hi i hi lo
  by_contra hn
  have he : co (A (i+1)) (P i) := by
    by_contra he
    exact (show P i ≠ A (i+1) by simp [P,A,R]) (Std.Trichotomous.trichotomous _ _ hn he)
  have h := move (i+1) i (n-(i+1)) (by omega) (by omega) he
  rw [show i+1+(n-(i+1)) = n by omega] at h
  exact last _ (by omega) h

/-- If the extension with the probe in session 1 satisfies SI, the vector of
the input in session 0 equals the vector of the probe. -/
theorem eq_of_sat (hs : ofTrace (input f ++ probe g) ⊨ .si) : f = g := by
  obtain ⟨co,hc⟩ := hs
  apply letter_injective
  exact forced (Q := fun i j => letter f i = letter g j) id hc
    (fun _ hj => (txn_one f g hj).1) (fun h => (starts hc h).2) (fun _ => ends hc)
    (fun _ hi _ hj => gap_key hc hi hj)
    (fun _ _ j _ h e => letter_ne g j (h.symm.trans e))

/-- At SI and SER, the session 1 probe succeeds after the session 0 input
exactly when the two bit vectors of length `n` agree. -/
theorem probe_iff {I : Level} (hi : .si ≤ I) (f g : Fin n → Bool) :
    ofTrace (input f ++ probe g) ⊨ I ↔ f = g :=
  ⟨fun h => eq_of_sat (h.mono hi),fun e => e ▸ (sat_match f).mono (Level.le_ser I)⟩

/-- For two bit vectors of length `n`, the session 0 inputs give the same version
list at every key. -/
theorem versions_eq (f g : Fin n → Bool) (k : ℕ) :
    versions (input f) k = versions (input g) k := by
  suffices ∀ p, versions (rows f p) k = versions (rows g p) k from this n
  intro p
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [rows_step,rows_step,versions_concat,versions_concat,row_write,row_write,ih]

open CC.ManyKeys (Graph Live Writer)
open Relation

private theorem live (f : Fin n → Bool) : ∃ G, Live (input f) G := by
  obtain ⟨h,_,hs⟩ := input_spec f
  obtain ⟨G,hG⟩ := CC.ManyKeys.verdictAfter_eq_true_iff.mp
    ((CC.ManyKeys.monitors_writerFirst _ h.1).mpr (hs.mono (Level.le_ser _)))
  exact ⟨G,h.1.noLateWriter,hG⟩

variable {G : Graph} {x y : ℕ × ℕ}

private theorem writer (h : Live (input f) G) (hx : x ∈ G.vers) :
    Writer (ofTrace (input f)) x (R x.2) := by
  have he : ∃ a, (input f)[x.2]? = some a ∧ a.txn.lastWrite x.1 = some x.2 := by
    obtain ⟨b,hb,hw⟩ := (CC.ManyKeys.vers_run h.run x).mp hx
    refine ⟨b,?_,hw⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [initial_write] at hw
      split at hw
      · rw [← Option.some.inj hw]
        rfl
      contradiction
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    rw [row_write] at hw
    split at hw
    · rw [← Option.some.inj hw]
      simp [input,List.mem_range.mp hi]
    contradiction
  obtain ⟨a,ha,hw⟩ := he
  have e : ((input f).filter fun b => b.sid = 0) = input f := by
    simp [input,initial,List.filter_map,Function.comp_def,row]
  have ⟨ht,he⟩ := txn_ofTrace_of_getElem? (t := R x.2) (l := input f)
    (a := a) (by rw [e]; exact ha)
  exact (writer?_eq_some_iff (input_spec f).1.1.1).mpr ⟨ht,by rw [he,hw]⟩

private theorem before (h : Live (input f) G) :
    G.le x y = true ↔ x ∈ G.vers ∧ y ∈ G.vers ∧ x.2 ≤ y.2 := by
  constructor
  · intro e
    have ⟨hx,hy⟩ := h.inv.le_mem e
    refine ⟨hx,hy,le_of_not_gt fun lt => ?_⟩
    have hp := (h.inv.rep.path (writer h hx) (writer h hy)).mp e
    exact acyclic_iff.mp h.acyclic _ (TransGen.tail' hp
      (.inl (.inl ⟨rfl,lt,mem_of_writer? (writer h hx)⟩)))
  · rintro ⟨hx,hy,hle⟩
    apply (h.inv.rep.path (writer h hx) (writer h hy)).mpr
    rcases hle.eq_or_lt with e | lt
    · rw [e]
    exact .single (.inl (.inl ⟨rfl,lt,mem_of_writer? (writer h hy)⟩))

private theorem past (h : Live (input f) G) : x ∈ G.past y ↔ G.le x y = true := by
  refine ⟨h.inv.past_le,fun he => ?_⟩
  obtain ⟨hx,hy,hle⟩ := (before h).mp he
  apply (h.inv.past y).mem h.inv.rep (writer h hx)
  refine ⟨_,writer h hy,_,writer h hx,?_⟩
  rcases hle.eq_or_lt with e | lt
  · rw [e]
  exact .single (.inl ⟨rfl,lt,mem_of_writer? (writer h hy)⟩)

private theorem session (h : Live (input f) G) (s : ℕ) :
    x ∈ G.sess s ↔ s = 0 ∧ x ∈ G.vers := by
  constructor
  · intro he
    obtain ⟨a,ha,rfl⟩ := h.inv.sess_used he
    exact ⟨Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((input_spec f).2.1 a ha).1),
      h.inv.sess_mem he⟩
  · rintro ⟨rfl,hx⟩
    have hw := writer h hx
    exact (h.inv.sess 0).mem h.inv.rep hw ⟨_,hw,_,⟨mem_of_writer? hw,rfl⟩,.refl⟩

private theorem graph_eq {D : Graph} (hf : Live (input f) G) (hg : Live (input g) D) :
    G = D := by
  have hv : G.vers = D.vers := by
    ext x
    rw [CC.ManyKeys.vers_run hf.run,CC.ManyKeys.vers_run hg.run,← mem_versions,
      ← mem_versions,versions_eq f g]
  have he : G.le = D.le := by
    apply CC.ManyKeys.Order.ext
    intro x y
    rw [Bool.eq_iff_iff,before hf,before hg,hv]
  refine CC.ManyKeys.Graph.ext hv he ?_ ?_
  · funext s
    ext x
    rw [session hf,session hg,hv]
  · funext y
    ext x
    rw [past hf,past hg,he]

open CC.Window (windowChecker)

private theorem window_eq {d : ℕ} (hd : 2 ≤ d) (f g : Fin n → Bool) :
    (windowChecker d).run (input f) = (windowChecker d).run (input g) := by
  obtain ⟨G,hf⟩ := live f
  obtain ⟨D,hg⟩ := live g
  obtain rfl := graph_eq hf hg
  have h := CC.Window.sim_run hd ((input_spec f).1.mono (by omega))
  have e := CC.Window.sim_run hd ((input_spec g).1.mono (by omega))
  rw [hf.run] at h
  rw [hg.run] at e
  cases hs : (windowChecker d).run (input f) with
  | none => rw [hs] at h; exact h.elim
  | some σ =>
    rw [hs] at h
    cases ht : (windowChecker d).run (input g) with
    | none => rw [ht] at e; exact e.elim
    | some τ =>
      rw [ht] at e
      have hc : σ.cells = τ.cells := by
        ext ⟨x,i⟩
        rw [h.1 x i,e.1 x i,versions_eq f g]
      have hp : σ.paths = τ.paths := by
        ext ⟨i,x,t⟩
        rw [h.2 i x t,e.2 i x t,hc]
      exact congrArg some (by cases σ; cases τ; simp_all)

/-- For depth at least two and SI or SER, different bit vectors of length `n`
give distinguishable inputs in session 0 on `stale d`. The probe uses session 1. -/
theorem distinguishable {d : ℕ} {I : Level} (hi : .si ≤ I) (hd : 2 ≤ d) (hne : f ≠ g) :
    OnlineChecker.Distinguishable I (Admissible.stale d) (input f) (input g) :=
  ⟨probe g,(stale_probe f g).mono hd,(stale_probe g g).mono hd,fun h =>
    hne ((probe_iff hi f g).mp (h.mpr ((probe_iff hi g g).mpr rfl)))⟩

/-- At depth at least two the session 0 inputs `input f` and `input g` for vectors of
length `n` admit the same continuations. The CC window checker monitors all of `stale d` and takes
the same state on both. For SI or SER each checker correct on all of `stale d`
takes the same state on the two inputs exactly when their bit vectors agree.
The separating probe uses session 1. -/
theorem states {d : ℕ} (hd : 2 ≤ d) (f g : Fin n → Bool) :
    OnlineChecker.SameFutures (Admissible.stale d) (input f) (input g) ∧
    (windowChecker d).Monitors .cc (Admissible.stale d) ∧
    (windowChecker d).run (input f) = (windowChecker d).run (input g) ∧
    ∀ I : Level, .si ≤ I → ∀ C : OnlineChecker ℕ ℕ,
      C.Monitors I (Admissible.stale d) →
      (C.run (input f) = C.run (input g) ↔ f = g) := by
  refine ⟨CC.Window.sameFutures_of_versions ((input_spec f).1.mono (by omega))
    ((input_spec g).1.mono (by omega)) (versions_eq f g),CC.Window.monitors d,
    window_eq hd f g,fun I hi C hc => ⟨fun he => ?_,fun e => e ▸ rfl⟩⟩
  by_contra hn
  exact hc.run_ne_of_distinguishable (distinguishable hi hd hn) he

end IsolationMonitoring.Optimal.Blind.Slots
