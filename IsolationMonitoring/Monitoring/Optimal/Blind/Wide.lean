module

public import IsolationMonitoring.Monitoring.Optimal.Blind.Slots
public import IsolationMonitoring.Monitoring.SingleSession.StoreLowerBound

/-!
# One bit per data key in each gap

Session 0 writes all `m` data keys and two more keys at each row. The row reads
the preceding value of each data key with a false bit. Of the two other keys
it reads one, in alternation. A marker has writes only at the start and end.

The probe in session 1 reads the first marker value at each step and overwrites
the marker at its last step. The marker and the alternating keys force each step
into the gap with its own index in any SI commit order. The probe succeeds at
SI and SER exactly when each data bit it sets is also set in the input.

At depth at least two, each checker correct on all of `stale d` for SI or SER
needs at least `(K-3)*(V-1)` bits there under the name limits with `S ≥ 1`,
`K ≥ 4` and `V ≥ 2`. The name limits apply only to the counted inputs.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind

namespace Wide

open History Staleness

variable {m n i j k v : ℕ} {f g : Fin m → Fin n → Bool}

/-- In gap `i`, key `k < m` is free when `i < n` and bit `(k,i)` is true.
Of the keys at least `m`, only `m + i%2` is free. -/
def free (f : Fin m → Fin n → Bool) (i k : ℕ) : Bool :=
  if hk : k < m then if hi : i < n then f ⟨k,hk⟩ ⟨i,hi⟩ else false
  else decide (k = m + i%2)

/-- Read value `a` at the keys of `r`, then write value `b` at the keys of `w`. -/
def batch (r w : List ℕ) (a b : ℕ) : Txn ℕ ℕ :=
  ⟨(r.map fun k => .read k a) ++ w.map fun k => .write k b⟩

/-- Session 0 initializes all `m+3` keys to 0. -/
def initial (m : ℕ) : Arrival ℕ ℕ :=
  ⟨0,batch [] (List.range (m+3)) 0 0⟩

/-- Session 0 reads `i` at each key below `m+2` that is not free and writes `i+1`
at all keys below `m+2`. It also writes `i+1` at key `m+2` if `i+1 = n`. -/
def row (f : Fin m → Fin n → Bool) (i : ℕ) : Arrival ℕ ℕ :=
  let ks := List.range (m+2)
  ⟨0,batch (ks.filter fun k => !(free f i k))
    (ks ++ if i+1 = n then [m+2] else []) i (i+1)⟩

/-- Session 1 reads 0 at key `m+2` and writes `n+1+i` at each free key below `m+2`.
It also writes `n+1+i` at key `m+2` if `i+1 = n`. -/
def put (g : Fin m → Fin n → Bool) (i : ℕ) : Arrival ℕ ℕ :=
  ⟨1,batch [m+2] (((List.range (m+2)).filter (free g i)) ++
    if i+1 = n then [m+2] else []) 0 (n+1+i)⟩

/-- The initial transaction and all `n` rows of session 0. -/
def input (f : Fin m → Fin n → Bool) := initial m :: (List.range n).map (row f)

/-- All `n` transactions of the probe in session 1. -/
def probe (g : Fin m → Fin n → Bool) := (List.range n).map (put g)

/-- The last write of `k` has value `b` if `k` occurs in `w`. Otherwise it is absent. -/
theorem batch_write (r w : List ℕ) (a b k : ℕ) :
    (batch r w a b).lastWrite k = if k ∈ w then some b else none := by
  induction r with
  | nil => exact SingleSession.lastWrite_writeFun w (fun _ => b) k
  | cons _ _ ih => exact ih

/-- The batch is internally consistent. Its external reads have keys `r` and value `a`. -/
theorem batch_ok (r w : List ℕ) (a b : ℕ) :
    (batch r w a b).IntConsistent ∧ (batch r w a b).extReads = r.map (·,a) := by
  induction r with
  | nil => exact SingleSession.writeFun_readsNothing w (fun _ => b)
  | cons k r ih => exact ⟨ih.1,congrArg (List.cons (k,a)) ih.2⟩

private theorem initial_write (m k : ℕ) :
    (initial m).txn.lastWrite k = if k < m+3 then some 0 else none := by
  simp [initial,batch_write]

private theorem row_write (f : Fin m → Fin n → Bool) (i k : ℕ) :
    (row f i).txn.lastWrite k =
      if k < m+2 ∨ k = m+2 ∧ i+1 = n then some (i+1) else none := by
  by_cases he : i+1 = n <;> simp [row,batch_write,he]

private theorem row_read (f : Fin m → Fin n → Bool) (i : ℕ) (x : ℕ × ℕ) :
    x ∈ (row f i).txn.extReads ↔ x.1 < m+2 ∧ free f i x.1 = false ∧ x.2 = i := by
  rcases x with ⟨k,v⟩
  simp [row,(batch_ok _ _ _ _).2,eq_comm (a := i),and_assoc]

private theorem put_write (g : Fin m → Fin n → Bool) (i k : ℕ) :
    (put g i).txn.lastWrite k =
      if k < m+2 ∧ free g i k ∨ k = m+2 ∧ i+1 = n then some (n+1+i) else none := by
  by_cases he : i+1 = n <;> simp [put,batch_write,he]

private theorem put_read (g : Fin m → Fin n → Bool) (i : ℕ) :
    (put g i).txn.extReads = [(m+2,0)] := (batch_ok _ _ _ _).2

private def rows (f : Fin m → Fin n → Bool) (p : ℕ) :=
  initial m :: (List.range p).map (row f)

private theorem rows_step (f : Fin m → Fin n → Bool) (p : ℕ) :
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

private theorem rows_ok (f : Fin m → Fin n → Bool) (i : ℕ) :
    (ofTrace (rows f i)).Differentiated ∧ (ofTrace (rows f i)).IntConsistent := by
  induction i with
  | zero =>
    change (ofTrace ([] ++ [initial m])).Differentiated ∧
      (ofTrace ([] ++ [initial m])).IntConsistent
    rw [differentiated_ofTrace_concat_iff,intConsistent_ofTrace_concat_iff]
    exact ⟨⟨by decide,by simp⟩,by decide,(batch_ok _ _ _ _).1⟩
  | succ i ih =>
    rw [rows_step,differentiated_ofTrace_concat_iff,intConsistent_ofTrace_concat_iff]
    refine ⟨⟨ih.1,?_⟩,ih.2,(batch_ok _ _ _ _).1⟩
    intro a ha k v he
    have hv := rows_value ha he
    rw [row_write]
    split <;> simp
    omega

private theorem names (f : Fin m → Fin n → Bool) : NamesBelow 1 (m+3) (n+1) (input f) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | hm
  · simp [initial,batch]
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  have h := List.mem_range.mp hi
  refine ⟨Nat.zero_lt_one,fun o ho => ?_⟩
  rcases List.mem_append.mp ho with hr | hw
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
    have := List.mem_range.mp (List.mem_filter.mp hk).1
    exact ⟨by change k < m+3; omega,Nat.lt_succ_of_lt h⟩
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
    by_cases he : i+1 = n <;> simp [he] at hk <;> simp <;> omega

private def merge (f g : Fin m → Fin n → Bool) (b : Bool) (p : ℕ) :=
  initial m :: (List.range p).flatMap fun i => (if b then [put g i] else []) ++ [row f i]

private theorem merge_step (f g : Fin m → Fin n → Bool) (b : Bool) (i : ℕ) :
    merge f g b (i+1) = merge f g b i ++ (if b then [put g i] else []) ++ [row f i] := by
  simp [merge,List.range_succ]

private theorem merge_false (f : Fin m → Fin n → Bool) : merge f f false n = input f := by
  simp [merge,input]
  generalize List.range n = l
  induction l <;> simp_all

private theorem permitted (h : ∀ k i, g k i = true → f k i = true) (i k : ℕ)
    (hg : free g i k = true) : free f i k = true := by
  unfold free at *
  split_ifs at * <;> first | exact hg | exact h _ _ hg

private theorem merge_fresh (h : ∀ k i, g k i = true → f k i = true) (b : Bool) (hi : i ≤ n) :
    Fresh 1 (merge f g b i) ∧
    (∀ k < m+2, i ∈ (versions (merge f g b i) k).take 1) ∧
    (i < n → versions (merge f g b i) (m+2) = [0]) := by
  induction i with
  | zero =>
    change Fresh 1 [initial m] ∧ (∀ k < m+2, 0 ∈ (versions [initial m] k).take 1) ∧
      (0 < n → versions [initial m] (m+2) = [0])
    refine ⟨OnlineChecker.fresh_of_extReads_eq_nil ?_,fun k hk => ?_,fun _ => ?_⟩
    · simp [initial,(batch_ok _ _ _ _).2]
    · simp [versions,initial_write,show k < m+3 by omega]
    · simp [versions,initial_write]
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
      have hn : free g i x.1 ≠ true := fun ht => by
        have := permitted h _ _ ht
        simp [he] at this
      have ht : (put g i).txn.lastWrite x.1 = none := by
        simp [put_write,hn,ne_of_lt hk]
      cases b <;> simpa [versions_concat,ht,hv] using hl x.1 hk
    · intro k hk
      rw [versions_concat]
      simp [row_write,hk]
    · intro hlt
      rw [versions_concat]
      cases b <;> simp [versions_concat,row_write,put_write,hm,ne_of_lt hlt]

private theorem marker (f : Fin m → Fin n → Bool) :
    0 ∈ (versions (input f) (m+2)).take 2 := by
  rw [← merge_false]
  cases n with
  | zero => simp [merge,versions,initial_write]
  | succ p =>
    have h := (merge_fresh (f := f) (g := f) (fun _ _ => id) false
      (i := p) (by omega)).2.2 (by omega)
    simp [merge_step,versions_concat,row_write,h]

/-- The input in session 0 is in `stale 1`, uses keys below `m+3` and values
below `n+1` and satisfies SER. -/
theorem input_spec (f : Fin m → Fin n → Bool) :
    Admissible.stale 1 (input f) ∧ NamesBelow 1 (m+3) (n+1) (input f) ∧
      ofTrace (input f) ⊨ .ser := by
  have hf : Fresh 1 (input f) :=
    merge_false f ▸ (merge_fresh (f := f) (g := f) (fun _ _ => id) false le_rfl).1
  have ho := rows_ok f n
  exact ⟨Admissible.stale_iff.mpr ⟨ho.1,ho.2,hf⟩,names f,sat_of_fresh_one .ser ho.1 hf⟩

private theorem extension (f g : Fin m → Fin n → Bool) (hi : i ≤ n) :
    let p := input f ++ (List.range i).map (put g)
    Admissible.stale 2 p ∧ (i < n → 0 ∈ (versions p (m+2)).take 2) := by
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
    refine ⟨⟨⟨ha.1.1,?_⟩,⟨ha.1.2.1,(batch_ok _ _ _ _).1⟩,ha.2,?_⟩,?_⟩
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
    · simpa only [put_read,List.forall_mem_singleton] using hm
    · intro h
      rw [versions_concat]
      simpa [put_write,ne_of_lt h] using hm

/-- Any session 0 input and session 1 probe with the same dimensions give
an extension in `stale 2`. -/
theorem stale_probe (f g : Fin m → Fin n → Bool) :
    Admissible.stale 2 (input f ++ probe g) := (extension f g le_rfl).1

private theorem merge_sessions (f g : Fin m → Fin n → Bool) (s p : ℕ) :
    ((rows f p ++ (List.range p).map (put g)).filter fun a => a.sid = s) =
      ((merge f g true p).filter fun a => a.sid = s) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [rows_step,merge_step,List.range_succ,List.map_append,List.map_singleton]
    rw [List.filter_append] at ih
    simp only [List.filter_append,← ih]
    by_cases hs : s = 0
    · subst s
      have hz : (((List.range p).map (put g)).filter fun a => a.sid = 0) = [] := by
        simp [List.filter_map,Function.comp_def,put]
      simp [hz,put]
    · simp [row,Ne.symm hs]

private theorem sat (h : ∀ k i, g k i = true → f k i = true) :
    ofTrace (input f ++ probe g) ⊨ .ser := by
  have he (s) : (ofTrace (input f ++ probe g)).session s =
      (ofTrace (merge f g true n)).session s := by
    rw [session_ofTrace,session_ofTrace]
    exact congrArg (List.map Arrival.txn) (merge_sessions f g s n)
  have hd : (ofTrace (merge f g true n)).Differentiated :=
    Differentiated.of_le (fun s => by rw [he]) (stale_probe f g).1.1
  exact Sat.of_le (fun s => by rw [he]) hd
    (sat_of_fresh_one .ser hd (merge_fresh h true le_rfl).1)

private abbrev hist (f g : Fin m → Fin n → Bool) := ofTrace (input f ++ probe g)
private abbrev R (i : ℕ) : TxnId := ⟨0,i⟩
private abbrev P (i : ℕ) : TxnId := ⟨1,i⟩

private theorem txn_zero (f g : Fin m → Fin n → Bool) (hi : i ≤ n) :
    R i ∈ hist f g ∧
      (hist f g).txn (R i) = ((input f)[i]'(by simp [input]; omega)).txn := by
  apply txn_ofTrace_of_getElem?
  have h₁ : ((input f).filter fun a => a.sid = 0) = input f := by
    simp [input,initial,List.filter_map,Function.comp_def,row]
  have h₂ : ((probe g).filter fun a => a.sid = 0) = [] := by
    simp [probe,List.filter_map,Function.comp_def,put]
  rw [List.filter_append,h₁,h₂,List.append_nil]
  exact List.getElem?_eq_getElem _

private theorem txn_one (f g : Fin m → Fin n → Bool) (hi : i < n) :
    P i ∈ hist f g ∧ (hist f g).txn (P i) = (put g i).txn := by
  apply txn_ofTrace_of_getElem?
  simp [input,probe,initial,List.filter_map,Function.comp_def,row,put,hi]

private theorem data (f g : Fin m → Fin n → Bool) (hi : i ≤ n) (hk : k < m+2) :
    ((hist f g).txn (R i)).lastWrite k = some i := by
  rw [(txn_zero f g hi).2]
  cases i with
  | zero => exact (initial_write m k).trans (ite_eq_left (by omega))
  | succ i => simp [input,row_write,hk]

private theorem gap {co : TxnId → TxnId → Prop}
    (hc : IsCommitOrder .si (hist f g).toAbs co) (hi : i < n) (hj : j < n)
    (ha : co (R i) (P j)) (hb : co (P j) (R (i+1)))
    (hk : k < m+2) (hg : free g j k = true) : free f i k = true := by
  have hd := (stale_probe f g).1.1
  by_contra hn
  have hr : (hist f g).toAbs.wrK k (R i) (R (i+1)) := by
    refine mem_toAbs_reads.mpr ⟨i,?_,(writer?_eq_some_iff hd).mpr
      ⟨(txn_zero f g hi.le).1,data f g hi.le hk⟩⟩
    rw [(txn_zero f g hi).2]
    simp only [input,List.getElem_cons_succ,List.getElem_map,List.getElem_range]
    exact (row_read _ _ _).mpr ⟨hk,by simpa using hn,rfl⟩
  apply _root_.IsolationMonitoring.Optimal.Blind.no_middle hc hr _ _ ha hb
  · apply toAbs_writes_iff.mpr
    rw [(txn_one f g hj).2]
    apply Txn.writes_of_lastWrite (v := n+1+j)
    simp [put_write,hk,hg]
  · exact toAbs_writes_iff.mpr (Txn.writes_of_lastWrite (data f g hi hk))

private theorem marker_read (f g : Fin m → Fin n → Bool) (hi : i < n) :
    (hist f g).toAbs.wrK (m+2) (R 0) (P i) := by
  obtain ⟨hm,he⟩ := txn_zero f g (Nat.zero_le _)
  refine mem_toAbs_reads.mpr ⟨0,?_,(writer?_eq_some_iff (stale_probe f g).1.1).mpr ⟨hm,?_⟩⟩
  · simp [(txn_one f g hi).2,put_read]
  · rw [he]
    simp [input,initial_write]

private theorem ends {co : TxnId → TxnId → Prop}
    (hc : IsCommitOrder .si (hist f g).toAbs co) (hi : i+1 = n) :
    ¬ co (R n) (P i) := by
  subst n
  have h : co (R 0) (R (i+1)) :=
    hc.rel_le _ _ (.inl ⟨rfl,Nat.zero_lt_succ i,(txn_zero f g le_rfl).1⟩)
  apply _root_.IsolationMonitoring.Optimal.Blind.no_middle hc
    (marker_read f g (Nat.lt_succ_self i)) _ _ h
  · apply toAbs_writes_iff.mpr
    rw [(txn_zero f g le_rfl).2]
    apply Txn.writes_of_lastWrite (v := i+1)
    simp [input,row_write]
  · apply toAbs_writes_iff.mpr
    rw [(txn_one f g (Nat.lt_succ_self i)).2]
    apply Txn.writes_of_lastWrite (v := i+1+1+i)
    simp [put_write]

private theorem necessary (hs : ofTrace (input f ++ probe g) ⊨ .si) :
    ∀ k i, g k i = true → f k i = true := by
  obtain ⟨co,hc⟩ := hs
  let Q := fun i j => ∀ k < m+2, free g j k = true → free f i k = true
  have parity {i j : ℕ} (h : Q i j) : j%2 = i%2 := by
    have hm : ¬ m+j%2 < m := by omega
    have he := h (m+j%2) (by omega) (by simp [free,hm])
    simpa [free,hm] using he
  have h : ∀ i < n, Q i i := by
    refine _root_.IsolationMonitoring.Optimal.Blind.forced id hc
      (fun _ hj => (txn_one f g hj).1)
      (fun hn => hc.rel_le _ _ (.inr (marker_read f g hn).wr)) (fun _ => ends hc)
      (fun _ hi _ hj ha hb _ => gap hc hi hj ha hb) ?_
    intro i _ j _ ha hb
    have := parity ha
    have := parity hb
    omega
  rintro ⟨k,hk⟩ ⟨i,hi⟩
  simpa [free,hk,hi] using h i hi k (by omega)

/-- For SI or SER, the session 1 probe succeeds after the session 0 input
exactly when every true bit of the probe is true in the input. -/
theorem probe_iff {I : Level} (hi : .si ≤ I) (f g : Fin m → Fin n → Bool) :
    ofTrace (input f ++ probe g) ⊨ I ↔ ∀ k i, g k i = true → f k i = true :=
  ⟨fun h => necessary (h.mono hi),fun h => (sat h).mono (Level.le_ser I)⟩

/-- Different matrices give distinguishable session 0 inputs on `stale d`
at SI or SER when `d ≥ 2`. A probe in session 1 separates them. -/
theorem distinguishable {d : ℕ} {I : Level} (hi : .si ≤ I) (hd : 2 ≤ d) (hne : f ≠ g) :
    OnlineChecker.Distinguishable I (Admissible.stale d) (input f) (input g) := by
  by_cases h : ∀ k i, g k i = true → f k i = true
  · refine ⟨probe f,(stale_probe f f).mono hd,(stale_probe g f).mono hd,fun he => hne ?_⟩
    have h' := (probe_iff hi g f).mp (he.mp ((probe_iff hi f f).mpr (fun _ _ => id)))
    exact funext fun k => funext fun i => Bool.eq_iff_iff.mpr ⟨h' k i,h k i⟩
  exact ⟨probe g,(stale_probe f g).mono hd,(stale_probe g g).mono hd,fun he =>
    h ((probe_iff hi f g).mp (he.mpr ((probe_iff hi g g).mpr (fun _ _ => id))))⟩

end Wide

/-- For SI or SER, depth at least two, `K ≥ 4`, `V ≥ 2` and `S ≥ 1`, each checker
correct on all of `stale d` needs at least `(K-3)*(V-1)` bits on that set with
`NamesBelow S K V`. The inputs use session 0. The probes use session 1. -/
theorem needsBits_wide {d K V S : ℕ} {I : Level} (hi : .si ≤ I) (hd : 2 ≤ d)
    (hk : 4 ≤ K) (hv : 2 ≤ V) (hs : 1 ≤ S) :
    OnlineChecker.NeedsBits I (Admissible.stale d)
      (fun l => Admissible.stale d l ∧ NamesBelow S K V l) ((K-3)*(V-1)) := by
  intro C hc b hb
  apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
  have card : Fintype.card (Fin (K-3) → Fin (V-1) → Bool) = 2^((K-3)*(V-1)) := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool,
      ← Nat.pow_mul,Nat.mul_comm]
  rw [← card]
  refine hc.card_le_two_pow_of_distinguishable Wide.input ?_ ?_ hb
  · intro f
    obtain ⟨ha,hn,_⟩ := Wide.input_spec f
    exact ⟨ha.mono (by omega),hn.mono hs (by omega) (by omega)⟩
  · exact fun _ _ he => Wide.distinguishable hi hd he

end IsolationMonitoring.Optimal.Blind
