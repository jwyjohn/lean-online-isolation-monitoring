module

public import IsolationMonitoring.Monitoring.Optimal.Blind.Wide

/-!
# A choice of position for every data key in each round

There are `m` data keys, `m` keys with fixed positions and one marker.
Each round has `m` positions. Each data key can choose any one of them.
At each position session 0 updates the assigned keys, then overwrites them
without a read. Between these two transactions a probe can write those keys.
The update at the next occurrence of a key rules out writes in between.

The marker and the keys with fixed positions force the steps of a session 1
probe to respect all the choices. Matching choices allow a serial execution.
This gives `m*n` independent choices from an alphabet of size `m` with `n`
rounds, `2*m+1` keys and `2*n+2` values in the input, at every depth from two.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind
namespace Schedule

open History Staleness
open Wide (batch batch_ok batch_write)

variable {m n i j k v r : ℕ} {f g : Fin m → Fin n → Fin m}

/-- The position of key `k` in round `r`. Use the chosen position for `k < m` and
`r < n`. Otherwise use `k % m`. -/
def pick (f : Fin m → Fin n → Fin m) (k r : ℕ) :=
  if hk : k < m then if hr : r < n then (f ⟨k,hk⟩ ⟨r,hr⟩).val else k%m else k%m

/-- All keys below `2*m` assigned to position `i%m` of round `i/m`. -/
def keys (f : Fin m → Fin n → Fin m) (i : ℕ) :=
  (List.range (2*m)).filter fun k => pick f k (i/m) == i%m

/-- Session 0 writes value 0 at all keys below `2*m+1`. -/
def initial (m : ℕ) : Arrival ℕ ℕ :=
  ⟨0,batch [] (List.range (2*m+1)) 0 0⟩

/-- Session 0 reads `2*(i/m)` and writes `2*(i/m)+1` at the keys of position `i`. -/
def enter (f : Fin m → Fin n → Fin m) (i : ℕ) : Arrival ℕ ℕ :=
  ⟨0,batch (keys f i) (keys f i) (2*(i/m)) (2*(i/m)+1)⟩

/-- Session 0 writes `2*(i/m)+2` at the keys of position `i` without a read. -/
def leave (f : Fin m → Fin n → Fin m) (i : ℕ) : Arrival ℕ ℕ :=
  ⟨0,batch [] (keys f i) 0 (2*(i/m)+2)⟩

/-- Session 0 reads `2*n` at each key below `2*m`. It writes `2*n+1` at these keys
and at the marker `2*m`. -/
def finish (m n : ℕ) : Arrival ℕ ℕ :=
  ⟨0,batch (List.range (2*m)) (List.range (2*m+1)) (2*n) (2*n+1)⟩

/-- Session 1 reads marker value 0. It writes `2*n+2+i` at all assigned keys
and also at the marker if `i+1 = n*m`. -/
def put (g : Fin m → Fin n → Fin m) (i : ℕ) : Arrival ℕ ℕ :=
  ⟨1,batch [2*m] (keys g i ++ if i+1 = n*m then [2*m] else []) 0 (2*n+2+i)⟩

/-- The initial transaction and the first `p` pairs in session 0. -/
def rows (f : Fin m → Fin n → Fin m) (p : ℕ) :=
  initial m :: (List.range p).flatMap fun i => [enter f i,leave f i]

/-- The session 0 input with `n` rounds and a final transaction. -/
def input (f : Fin m → Fin n → Fin m) := rows f (n*m) ++ [finish m n]

/-- The probe of `n*m` steps in session 1. -/
def probe (g : Fin m → Fin n → Fin m) := (List.range (n*m)).map (put g)

private theorem mem_keys : k ∈ keys f i ↔ k < 2*m ∧ pick f k (i/m) = i%m := by
  simp [keys]

private def pos (f : Fin m → Fin n → Fin m) (k r : ℕ) := pick f k r + m*r

private theorem coords (hm : 0 < m) (f : Fin m → Fin n → Fin m) (k r : ℕ) :
    pos f k r % m = pick f k r ∧ pos f k r / m = r := by
  have h : pick f k r < m := by
    unfold pick
    split_ifs <;> first | exact Fin.isLt _ | exact Nat.mod_lt _ hm
  simp [pos,Nat.add_mul_div_left _ _ hm,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]

private theorem active (hm : 0 < m) (f : Fin m → Fin n → Fin m) (hk : k < 2*m) (r : ℕ) :
    k ∈ keys f (pos f k r) := by
  rw [mem_keys,(coords hm f k r).1,(coords hm f k r).2]
  exact ⟨hk,rfl⟩

private theorem before (hm : 0 < m) (f : Fin m → Fin n → Fin m) (k : ℕ) :
    pos f k r < i*m ↔ r < i := by
  rw [← Nat.div_lt_iff_lt_mul hm,(coords hm f k r).2]

private def Next (f : Fin m → Fin n → Fin m) (k i r : ℕ) : Prop :=
  i ≤ pos f k r ∧ ∀ a < r, pos f k a < i

private theorem current (hm : 0 < m) (h : Next f k i r) (hk : k < 2*m) :
    k ∈ keys f i ↔ pos f k r = i := by
  constructor
  · intro hx
    have he : pos f k (i/m) = i := by
      rw [pos,(mem_keys.mp hx).2,Nat.mod_add_div]
    have hr : r = i/m := by
      have hu := Nat.div_le_div_right h.1 (c := m)
      rw [(coords hm f k r).2] at hu
      by_contra hn
      exact (h.2 (i/m) (by omega)).ne he
    rwa [hr]
  · rintro rfl
    exact active hm f hk r

private theorem next_step (hm : 0 < m) (h : Next f k i r) (hk : k < 2*m) :
    if k ∈ keys f i then Next f k (i+1) (r+1) else Next f k (i+1) r := by
  split
  next hx =>
    have he := (current hm h hk).mp hx
    refine ⟨?_,fun a ha => ?_⟩
    · have h₁ := (before (i := r+1) hm f k).mpr (Nat.lt_succ_self r)
      have h₂ := mt (before (r := r+1) (i := r+1) hm f k).mp (Nat.lt_irrefl _)
      omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with lt | rfl
    · exact Nat.lt_succ_of_lt (h.2 a lt)
    omega
  next hx =>
    have := mt (current hm h hk).mpr hx
    exact ⟨lt_of_le_of_ne h.1 (Ne.symm this),fun a ha => Nat.lt_succ_of_lt (h.2 a ha)⟩

private theorem next_end (hm : 0 < m) (h : Next f k (n*m) r) : r = n := by
  have hl : ¬ r < n := fun he => (not_lt.mpr h.1) ((before hm f k).mpr he)
  have hu : ¬ n < r := fun he => (Nat.lt_irrefl n) ((before hm f k).mp (h.2 n he))
  omega

private theorem step (f : Fin m → Fin n → Fin m) (p : ℕ) :
    rows f (p+1) = rows f p ++ [enter f p] ++ [leave f p] := by
  simp [rows,List.range_succ]

private theorem marker (f : Fin m → Fin n → Fin m) (p : ℕ) :
    versions (rows f p) (2*m) = [0] := by
  induction p with
  | zero => simp [rows,versions,initial,batch_write]
  | succ p ih =>
    rw [step,versions_concat,versions_concat]
    simp [enter,leave,batch_write,mem_keys,ih]

private theorem values (hm : 0 < m) (f : Fin m → Fin n → Fin m) (hk : k < 2*m) (i : ℕ) :
    ∃ r, Next f k i r ∧ ∀ v ∈ versions (rows f i) k, v ≤ 2*r := by
  induction i with
  | zero =>
    refine ⟨0,⟨Nat.zero_le _,by simp⟩,?_⟩
    simp [rows,versions,initial,batch_write,show k < 2*m+1 by omega]
  | succ i ih =>
    obtain ⟨r,hr,hv⟩ := ih
    have h := next_step hm hr hk
    by_cases hx : k ∈ keys f i
    · have he := (current hm hr hk).mp hx
      have e : i/m = r := he ▸ (coords hm f k r).2
      refine ⟨r+1,by simpa [hx] using h,?_⟩
      rw [step,versions_concat,versions_concat]
      simp [enter,leave,batch_write,hx,e,Nat.mul_succ]
      exact fun _ h => (hv _ h).trans (by omega)
    refine ⟨r,by simpa [hx] using h,?_⟩
    rw [step,versions_concat,versions_concat]
    simpa [enter,leave,batch_write,hx] using hv

private theorem rows_ok (hm : 0 < m) (f : Fin m → Fin n → Fin m) (i : ℕ) :
    (ofTrace (rows f i)).Differentiated ∧ (ofTrace (rows f i)).IntConsistent := by
  induction i with
  | zero =>
    change (ofTrace ([] ++ [initial m])).Differentiated ∧
      (ofTrace ([] ++ [initial m])).IntConsistent
    rw [differentiated_ofTrace_concat_iff,intConsistent_ofTrace_concat_iff]
    exact ⟨⟨by decide,by simp⟩,by decide,(batch_ok _ _ _ _).1⟩
  | succ i ih =>
    have limit (a : Arrival ℕ ℕ) (ha : a ∈ rows f i) (k v : ℕ)
        (he : a.txn.lastWrite k = some v) (hx : k ∈ keys f i) : v ≤ 2*(i/m) := by
      have hk := (mem_keys.mp hx).1
      obtain ⟨r,hr,hv⟩ := values hm f hk i
      have e := (current hm hr hk).mp hx
      rw [show i/m = r from e ▸ (coords hm f k r).2]
      exact hv v (mem_versions.mpr ⟨a,ha,he⟩)
    rw [step,differentiated_ofTrace_concat_iff,differentiated_ofTrace_concat_iff,
      intConsistent_ofTrace_concat_iff,intConsistent_ofTrace_concat_iff]
    refine ⟨⟨⟨ih.1,?_⟩,?_⟩,⟨ih.2,(batch_ok _ _ _ _).1⟩,(batch_ok _ _ _ _).1⟩
    · intro a ha k v he
      by_cases h : k ∈ keys f i
      · have := limit a ha k v he h
        simp [enter,batch_write,h]
        omega
      simp [enter,batch_write,h]
    · intro a ha k v he
      by_cases h : k ∈ keys f i
      · simp [leave,batch_write,h]
        rcases List.mem_append.mp ha with ha | ha
        · have := limit a ha k v he h
          omega
        rw [List.mem_singleton.mp ha] at he
        simp [enter,batch_write,h] at he
        omega
      simp [leave,batch_write,h]

private theorem names (hm : 0 < m) (f : Fin m → Fin n → Fin m) :
    NamesBelow 1 (2*m+1) (2*n+2) (input f) := by
  have bound (r w : List ℕ) (a b : ℕ) (hr : ∀ k ∈ r, k < 2*m+1)
      (hw : ∀ k ∈ w, k < 2*m+1) (ha : a < 2*n+2) (hb : b < 2*n+2) :
      ∀ o ∈ (batch r w a b).ops, o.key < 2*m+1 ∧ o.val < 2*n+2 := by
    intro o ho
    rcases List.mem_append.mp ho with h | h <;> obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    · exact ⟨hr k hk,ha⟩
    exact ⟨hw k hk,hb⟩
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · rcases List.mem_cons.mp h with rfl | h
    · exact ⟨Nat.zero_lt_one,bound _ _ _ _ (by simp) (by simp) (by omega) (by omega)⟩
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
    have := (Nat.div_lt_iff_lt_mul hm).mpr (List.mem_range.mp hi)
    have hx : ∀ k ∈ keys f i, k < 2*m+1 := fun _ hk => Nat.lt_succ_of_lt (mem_keys.mp hk).1
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨Nat.zero_lt_one,bound _ _ _ _ hx hx (by omega) (by omega)⟩
    rw [List.mem_singleton.mp h]
    exact ⟨Nat.zero_lt_one,bound _ _ _ _ (by simp) hx (by omega) (by omega)⟩
  rw [List.mem_singleton.mp h]
  exact ⟨Nat.zero_lt_one,bound _ _ _ _ (by simp; omega) (by simp) (by omega) (by omega)⟩

private theorem put_write (g : Fin m → Fin n → Fin m) (i k : ℕ) :
    (put g i).txn.lastWrite k =
      if k ∈ keys g i ∨ k = 2*m ∧ i+1 = n*m then some (2*n+2+i) else none := by
  by_cases he : i+1 = n*m <;> simp [put,batch_write,he]

private theorem put_read (g : Fin m → Fin n → Fin m) (i : ℕ) :
    (put g i).txn.extReads = [(2*m,0)] := (batch_ok _ _ _ _).2

private def merge (f : Fin m → Fin n → Fin m) (b : Bool) (p : ℕ) :=
  initial m :: (List.range p).flatMap fun i =>
    [enter f i] ++ (if b then [put f i] else []) ++ [leave f i]

private theorem merge_step (f : Fin m → Fin n → Fin m) (b : Bool) (p : ℕ) :
    merge f b (p+1) =
      merge f b p ++ [enter f p] ++ (if b then [put f p] else []) ++ [leave f p] := by
  simp [merge,List.range_succ]

private theorem merge_fresh (hm : 0 < m) (f : Fin m → Fin n → Fin m) (b : Bool)
    (hi : i ≤ n*m) :
    Fresh 1 (merge f b i) ∧ (i < n*m → versions (merge f b i) (2*m) = [0]) ∧
    ∀ k < 2*m, ∃ r, Next f k i r ∧ 2*r ∈ (versions (merge f b i) k).take 1 := by
  induction i with
  | zero =>
    refine ⟨OnlineChecker.fresh_of_extReads_eq_nil ?_,?_,fun k hk => ?_⟩
    · simp [merge,initial,(batch_ok _ _ _ _).2]
    · simp [merge,versions,initial,batch_write]
    · refine ⟨0,⟨Nat.zero_le _,by simp⟩,?_⟩
      simp [merge,versions,initial,batch_write,show k < 2*m+1 by omega]
  | succ i ih =>
    obtain ⟨hf,hz,hr⟩ := ih (by omega)
    specialize hz hi
    have h₁ : Fresh 1 (merge f b i ++ [enter f i]) := by
      refine fresh_concat.mpr ⟨hf,fun x hx => ?_⟩
      rw [enter] at hx
      simp only [(batch_ok _ _ _ _).2] at hx
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
      obtain ⟨r,he,hv⟩ := hr k (mem_keys.mp hk).1
      have eq := (current hm he (mem_keys.mp hk).1).mp hk
      simpa only [show i/m = r from eq ▸ (coords hm f k r).2] using hv
    rw [merge_step]
    refine ⟨fresh_concat.mpr ⟨?_,by simp [leave,(batch_ok _ _ _ _).2]⟩,?_,?_⟩
    · cases b
      · simpa
      · rw [ite_eq_left rfl,fresh_concat]
        exact ⟨h₁,by simp [put_read,versions_concat,enter,batch_write,mem_keys,hz]⟩
    · intro h
      cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false,List.append_nil,
        versions_concat] <;> simp [leave,enter,put_write,batch_write,mem_keys,hz,h.ne]
    · intro k hk
      obtain ⟨r,he,hv⟩ := hr k hk
      have h := next_step hm he hk
      by_cases hx : k ∈ keys f i
      · have eq := (current hm he hk).mp hx
        refine ⟨r+1,by simpa [hx] using h,?_⟩
        rw [versions_concat]
        simp [leave,batch_write,hx,show i/m = r from eq ▸ (coords hm f k r).2,Nat.mul_succ]
      refine ⟨r,by simpa [hx] using h,?_⟩
      cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false,List.append_nil,
        versions_concat] <;> simpa [leave,enter,put_write,batch_write,hx,hk.ne] using hv

private theorem serial (hm : 0 < m) (f : Fin m → Fin n → Fin m) (b : Bool) :
    Fresh 1 (merge f b (n*m) ++ [finish m n]) := by
  obtain ⟨hf,_,hr⟩ := merge_fresh hm f b le_rfl
  refine fresh_concat.mpr ⟨hf,fun x hx => ?_⟩
  simp only [finish,(batch_ok _ _ _ _).2] at hx
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
  obtain ⟨r,he,hv⟩ := hr k (List.mem_range.mp hk)
  exact next_end hm he ▸ hv

private theorem final_limit (hm : 0 < m) (f : Fin m → Fin n → Fin m)
    (hk : k < 2*m+1) (hv : v ∈ versions (rows f (n*m)) k) : v ≤ 2*n := by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
  · obtain ⟨r,he,hl⟩ := values hm f h (n*m)
    exact next_end hm he ▸ hl _ hv
  simp [marker] at hv
  omega

/-- For positive `m`, the session 0 input belongs to `stale 1`, uses keys below
`2*m+1` and values below `2*n+2`, and satisfies SER. -/
theorem input_spec (hm : 0 < m) (f : Fin m → Fin n → Fin m) :
    Admissible.stale 1 (input f) ∧ NamesBelow 1 (2*m+1) (2*n+2) (input f) ∧
      ofTrace (input f) ⊨ .ser := by
  have hf : Fresh 1 (input f) := serial hm f false
  obtain ⟨hd,ht⟩ := rows_ok hm f (n*m)
  have hd' : (ofTrace (input f)).Differentiated := by
    refine differentiated_ofTrace_concat_iff.mpr ⟨hd,fun a ha k v he => ?_⟩
    by_cases hk : k < 2*m+1
    · have := final_limit hm f hk (mem_versions.mpr ⟨a,ha,he⟩)
      simp [finish,batch_write,hk]
      omega
    simp [finish,batch_write,hk]
  exact ⟨Admissible.stale_iff.mpr ⟨hd',intConsistent_ofTrace_concat_iff.mpr
    ⟨ht,(batch_ok _ _ _ _).1⟩,hf⟩,names hm f,sat_of_fresh_one .ser hd' hf⟩

private theorem extension (hm : 0 < m) (f g : Fin m → Fin n → Fin m) (hi : i ≤ n*m) :
    let p := input f ++ (List.range i).map (put g)
    Admissible.stale 2 p ∧ (i < n*m → 0 ∈ (versions p (2*m)).take 2) := by
  induction i with
  | zero =>
    simp only [List.range_zero,List.map_nil,List.append_nil]
    refine ⟨(input_spec hm f).1.mono (by decide),?_⟩
    simp [input,versions_concat,finish,batch_write,marker]
  | succ i ih =>
    obtain ⟨ha,hz⟩ := ih (by omega)
    specialize hz hi
    simp only [List.range_succ,List.map_append,List.map_singleton,← List.append_assoc]
    rw [Admissible.stale_iff,differentiated_ofTrace_concat_iff,
      intConsistent_ofTrace_concat_iff,fresh_concat]
    refine ⟨⟨⟨ha.1.1,?_⟩,⟨ha.1.2.1,(batch_ok _ _ _ _).1⟩,ha.2,?_⟩,?_⟩
    · intro a h k v he
      have hv : v < 2*n+2+i := by
        rcases List.mem_append.mp h with h | h
        · have := ((names hm f).of_lastWrite h he).2
          omega
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
        have := List.mem_range.mp hj
        rw [put_write] at he
        split at he <;> simp_all only [Option.some.injEq,reduceCtorEq]
        omega
      rw [put_write]
      split <;> simp
      omega
    · simpa only [put_read,List.forall_mem_singleton] using hz
    · intro h
      rw [versions_concat]
      simpa [put_write,mem_keys,h.ne] using hz

/-- For positive `m`, each session 1 probe after any session 0 input of the same
dimensions belongs to `stale 2` together with that input. -/
theorem stale_probe (hm : 0 < m) (f g : Fin m → Fin n → Fin m) :
    Admissible.stale 2 (input f ++ probe g) := (extension hm f g le_rfl).1

private theorem filter_rows (f : Fin m → Fin n → Fin m) (s p : ℕ) :
    ((rows f p).filter fun a => a.sid = s) = if 0 = s then rows f p else [] := by
  induction p with
  | zero => by_cases h : 0 = s <;> first | subst s; rfl | simp [rows,initial,h]
  | succ p ih =>
    rw [step,List.filter_append,List.filter_append,ih]
    by_cases h : 0 = s <;> simp [enter,leave,h]

private theorem filter_merge (f : Fin m → Fin n → Fin m) (s p : ℕ) :
    ((merge f true p).filter fun a => a.sid = s) =
      if 0 = s then rows f p else (((List.range p).map (put f)).filter fun a => a.sid = s) := by
  induction p with
  | zero => by_cases h : 0 = s <;> first | subst s; rfl | simp [merge,initial,h]
  | succ p ih =>
    rw [step,merge_step,List.range_succ,List.map_append,List.map_singleton]
    simp only [List.filter_append,ih]
    by_cases h : 0 = s
    · subst s
      simp [enter,leave,put]
    simp [enter,leave,h]

private theorem sat (hm : 0 < m) (f : Fin m → Fin n → Fin m) :
    ofTrace (input f ++ probe f) ⊨ .ser := by
  have he (s) : (ofTrace (input f ++ probe f)).session s =
      (ofTrace (merge f true (n*m) ++ [finish m n])).session s := by
    rw [session_ofTrace,session_ofTrace]
    apply congrArg
    simp only [input,probe,List.filter_append,filter_merge,filter_rows]
    by_cases h : 0 = s
    · subst s
      simp [List.filter_map,Function.comp_def,put]
    simp [h,finish]
  have hd : (ofTrace (merge f true (n*m) ++ [finish m n])).Differentiated :=
    Differentiated.of_le (fun s => by rw [he]) (stale_probe hm f f).1.1
  exact Sat.of_le (fun s => by rw [he]) hd
    (sat_of_fresh_one .ser hd (serial hm f true))

private abbrev hist (f g : Fin m → Fin n → Fin m) := ofTrace (input f ++ probe g)
private abbrev R (i : ℕ) : TxnId := ⟨0,i⟩
private abbrev P (i : ℕ) : TxnId := ⟨1,i⟩
private abbrev cut (N i : ℕ) := if i = N then 2*i+1 else 2*i

private theorem len (f : Fin m → Fin n → Fin m) (p : ℕ) : (rows f p).length = 2*p+1 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [step]; simp [ih]; omega

private theorem at_pair (f : Fin m → Fin n → Fin m) {p : ℕ} (hi : i < p) :
    (rows f p)[2*i+1]? = some (enter f i) ∧ (rows f p)[2*i+2]? = some (leave f i) := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [step,List.append_assoc]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · rw [List.getElem?_append_left (by rw [len]; omega),
        List.getElem?_append_left (by rw [len]; omega)]
      exact ih h
    rw [List.singleton_append]
    rw [List.getElem?_append_right (by rw [len]),List.getElem?_append_right (by rw [len]; omega)]
    simp [len,show 2*i+2-(2*i+1) = 1 by omega]

private theorem txn_zero (f g : Fin m → Fin n → Fin m) {a : Arrival ℕ ℕ}
    (he : (input f)[i]? = some a) :
    R i ∈ hist f g ∧ (hist f g).txn (R i) = a.txn := by
  apply txn_ofTrace_of_getElem?
  simpa [input,probe,List.filter_append,filter_rows,List.filter_map,Function.comp_def,
    finish,put] using he

private theorem txn_one (f g : Fin m → Fin n → Fin m) (hi : i < n*m) :
    P i ∈ hist f g ∧ (hist f g).txn (P i) = (put g i).txn := by
  apply txn_ofTrace_of_getElem?
  simp [input,probe,List.filter_append,filter_rows,List.filter_map,Function.comp_def,
    finish,put,hi]

private theorem pair (f g : Fin m → Fin n → Fin m) (hi : i < n*m) :
    (R (2*i+1) ∈ hist f g ∧ (hist f g).txn (R (2*i+1)) = (enter f i).txn) ∧
    (R (2*i+2) ∈ hist f g ∧ (hist f g).txn (R (2*i+2)) = (leave f i).txn) := by
  constructor <;> apply txn_zero <;> rw [input,List.getElem?_append_left (by rw [len]; omega)]
  · exact (at_pair f hi).1
  exact (at_pair f hi).2

private theorem start (f g : Fin m → Fin n → Fin m) :
    R 0 ∈ hist f g ∧ (hist f g).txn (R 0) = (initial m).txn :=
  txn_zero f g (a := initial m) (by simp [input,rows])

private theorem last (f g : Fin m → Fin n → Fin m) :
    R (2*(n*m)+1) ∈ hist f g ∧ (hist f g).txn (R (2*(n*m)+1)) = (finish m n).txn := by
  apply txn_zero
  rw [input,List.getElem?_append_right (by rw [len])]
  simp [len]

private theorem source (hm : 0 < m) (g : Fin m → Fin n → Fin m) (hi : i < n*m)
    (hk : k < 2*m) (h : Next f k i r) :
    ∃ a ≤ 2*i, (hist f g).writer? k (2*r) = some (R a) := by
  have hd := (stale_probe hm f g).1.1
  cases r with
  | zero =>
    refine ⟨0,Nat.zero_le _,(writer?_eq_some_iff hd).mpr ⟨(start f g).1,?_⟩⟩
    rw [(start f g).2]
    simp [initial,batch_write,show k < 2*m+1 by omega]
  | succ r =>
    have hp := h.2 r (Nat.lt_succ_self _)
    obtain ⟨ht,he⟩ := (pair f g (hp.trans hi)).2
    refine ⟨2*pos f k r+2,by omega,(writer?_eq_some_iff hd).mpr ⟨ht,?_⟩⟩
    rw [he]
    simp [leave,batch_write,active hm f hk r,(coords hm f k r).2,Nat.mul_succ]

private theorem target (hm : 0 < m) (g : Fin m → Fin n → Fin m) (hi : i < n*m)
    (hk : k < 2*m) (h : Next f k i r) (hx : k ∉ keys f i) :
    ∃ a ≥ cut (n*m) (i+1), R a ∈ hist f g ∧
      (k,2*r) ∈ ((hist f g).txn (R a)).extReads ∧ (hist f g).toAbs.Writes (R a) k := by
  have hu : r ≤ n := by
    by_contra! hn
    exact (Nat.lt_irrefl n) ((before hm f k).mp ((h.2 n hn).trans hi))
  rcases hu.eq_or_lt with rfl | hr
  · refine ⟨2*(r*m)+1,by unfold cut; split <;> omega,(last f g).1,?_,?_⟩
    · simp [(last f g).2,finish,(batch_ok _ _ _ _).2,hk]
    apply toAbs_writes_iff.mpr
    rw [(last f g).2]
    apply Txn.writes_of_lastWrite (v := 2*r+1)
    simp [finish,batch_write,show k < 2*m+1 by omega]
  have hp := (before hm f k).mpr hr
  have ht : i < pos f k r := lt_of_le_of_ne h.1 (Ne.symm (mt (current hm h hk).mpr hx))
  obtain ⟨ha,he⟩ := (pair f g hp).1
  refine ⟨2*pos f k r+1,by unfold cut; split <;> omega,ha,?_,?_⟩
  · simp [he,enter,(batch_ok _ _ _ _).2,active hm f hk r,(coords hm f k r).2]
  apply toAbs_writes_iff.mpr
  rw [he]
  apply Txn.writes_of_lastWrite (v := 2*r+1)
  simp [enter,batch_write,active hm f hk r,(coords hm f k r).2]

private theorem left_mem (f g : Fin m → Fin n → Fin m) (hi : i < n*m) :
    R (cut (n*m) i) ∈ hist f g := by
  rw [cut,ite_eq_right hi.ne]
  cases i with
  | zero => exact (start f g).1
  | succ i =>
    rw [Nat.mul_succ]
    exact (pair f g (Nat.lt_of_succ_lt hi)).2.1

private theorem gap (hm : 0 < m) {co : TxnId → TxnId → Prop}
    (hc : IsCommitOrder .si (hist f g).toAbs co) (hi : i < n*m) (hj : j < n*m)
    (hl : co (R (cut (n*m) i)) (P j)) (hu : co (P j) (R (cut (n*m) (i+1))))
    (hg : k ∈ keys g j) : k ∈ keys f i := by
  have := hc.strictTotal
  have hk := (mem_keys.mp hg).1
  by_contra hx
  obtain ⟨r,hr,_⟩ := values hm f hk i
  obtain ⟨a,ha,hw⟩ := source hm g hi hk hr
  obtain ⟨z,hz,ht,he,hk'⟩ := target hm g hi hk hr hx
  have h₁ : co (R a) (P j) := by
    have h : a ≤ cut (n*m) i := by simp [cut,hi.ne,ha]
    rcases h.eq_or_lt with rfl | h
    · exact hl
    have hs : co (R a) (R (cut (n*m) i)) :=
      hc.rel_le _ _ (.inl ⟨rfl,h,left_mem f g hi⟩)
    exact IsTrans.trans _ _ _ hs hl
  have h₂ : co (P j) (R z) := by
    rcases hz.eq_or_lt with rfl | h
    · exact hu
    exact IsTrans.trans _ _ _ hu (hc.rel_le _ _ (.inl ⟨rfl,h,ht⟩))
  have wr : (hist f g).toAbs.wrK k (R a) (R z) := mem_toAbs_reads.mpr ⟨2*r,he,hw⟩
  apply _root_.IsolationMonitoring.Optimal.Blind.no_middle hc wr _ hk' h₁ h₂
  apply toAbs_writes_iff.mpr
  rw [(txn_one f g hj).2]
  apply Txn.writes_of_lastWrite (v := 2*n+2+j)
  simp [put_write,hg]

private theorem marker_read (hm : 0 < m) (f g : Fin m → Fin n → Fin m) (hi : i < n*m) :
    (hist f g).toAbs.wrK (2*m) (R 0) (P i) := by
  obtain ⟨ht,he⟩ := start f g
  refine mem_toAbs_reads.mpr ⟨0,?_,(writer?_eq_some_iff (stale_probe hm f g).1.1).mpr
    ⟨ht,?_⟩⟩
  · simp [(txn_one f g hi).2,put_read]
  simp [he,initial,batch_write]

private theorem ends (hm : 0 < m) {co : TxnId → TxnId → Prop}
    (hc : IsCommitOrder .si (hist f g).toAbs co) (hi : i+1 = n*m) :
    ¬ co (R (cut (n*m) (n*m))) (P i) := by
  rw [cut,ite_eq_left rfl]
  have h : co (R 0) (R (2*(n*m)+1)) :=
    hc.rel_le _ _ (.inl ⟨rfl,Nat.zero_lt_succ _,(last f g).1⟩)
  have ht : i < n*m := by omega
  apply _root_.IsolationMonitoring.Optimal.Blind.no_middle hc
    (marker_read hm f g ht) _ _ h
  · apply toAbs_writes_iff.mpr
    rw [(last f g).2]
    apply Txn.writes_of_lastWrite (v := 2*n+1)
    simp [finish,batch_write]
  apply toAbs_writes_iff.mpr
  rw [(txn_one f g ht).2]
  apply Txn.writes_of_lastWrite (v := 2*n+2+i)
  simp [put_write,hi]

private theorem fixed (hm : 0 < m) (h : ∀ k ∈ keys g j, k ∈ keys f i) : j%m = i%m := by
  have hl := Nat.mod_lt j hm
  have hx (a : Fin m → Fin n → Fin m) (r : ℕ) : pick a (j%m+m) r = j%m := by
    simp [pick,Nat.mod_eq_of_lt hl]
  have he := h (j%m+m) (mem_keys.mpr ⟨by omega,hx _ _⟩)
  exact (hx _ _).symm.trans (mem_keys.mp he).2

private theorem apart (hm : 2 ≤ m) (j : ℕ) : j%m ≠ (j+1)%m := by
  intro he
  have h₁ := Nat.mod_add_div j m
  have h₂ := Nat.mod_add_div (j+1) m
  by_cases h : (j+1)/m ≤ j/m
  · have := Nat.mul_le_mul_left m h
    omega
  have h' := Nat.mul_le_mul_left m (show j/m+1 ≤ (j+1)/m by omega)
  rw [Nat.mul_succ] at h'
  omega

private theorem necessary (hm : 2 ≤ m) (hs : ofTrace (input f ++ probe g) ⊨ .si) :
    f = g := by
  obtain ⟨co,hc⟩ := hs
  have hm' : 0 < m := by omega
  have h : ∀ i < n*m, ∀ k ∈ keys g i, k ∈ keys f i := by
    refine _root_.IsolationMonitoring.Optimal.Blind.forced
      (Q := fun i j => ∀ k ∈ keys g j, k ∈ keys f i) (cut (n*m)) hc
      (fun _ hj => (txn_one f g hj).1) ?_ (fun _ => ends hm' hc)
      (fun _ hi _ hj ha hb _ => gap hm' hc hi hj ha hb) ?_
    · intro hn
      rw [cut,ite_eq_right hn.ne]
      exact hc.rel_le _ _ (.inr (marker_read hm' f g hn).wr)
    exact fun _ _ j _ ha hb => apart hm j ((fixed hm' ha).trans (fixed hm' hb).symm)
  funext ⟨k,hk⟩ ⟨r,hr⟩
  have hx := h (pos g k r) ((before hm' g k).mpr hr) k (active hm' g (by omega) r)
  have he := (mem_keys.mp hx).2
  rw [(coords hm' g k r).2,(coords hm' g k r).1] at he
  exact Fin.ext (by simpa [pick,hk,hr] using he)

/-- When `m ≥ 2`, the session 1 probe succeeds at SI or SER after the session 0
input exactly when the choices of positions agree at every key and round. -/
theorem probe_iff {I : Level} (hi : .si ≤ I) (hm : 2 ≤ m)
    (f g : Fin m → Fin n → Fin m) : ofTrace (input f ++ probe g) ⊨ I ↔ f = g :=
  ⟨fun h => necessary hm (h.mono hi),fun e => e ▸ (sat (by omega) f).mono (Level.le_ser I)⟩

end Schedule

/-- At SI or SER with `d ≥ 2` and `S ≥ 1`, take `m ≥ 2` with
`2*m+1 ≤ K` and `2*n+2 ≤ V`. Every checker correct on all of `stale d` needs
at least `Nat.clog 2 (m^(m*n))` bits on this set with `NamesBelow S K V`.
The counted inputs use session 0. The separating probes use session 1. -/
theorem needsBits_schedule {d K V S m n : ℕ} {I : Level} (hi : .si ≤ I) (hd : 2 ≤ d)
    (hm : 2 ≤ m) (hk : 2*m+1 ≤ K) (hv : 2*n+2 ≤ V) (hs : 1 ≤ S) :
    OnlineChecker.NeedsBits I (Admissible.stale d)
      (fun l => Admissible.stale d l ∧ NamesBelow S K V l) (Nat.clog 2 (m^(m*n))) := by
  intro C hc b hb
  apply Nat.clog_le_of_le_pow
  have card : Fintype.card (Fin m → Fin n → Fin m) = m^(m*n) := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      ← Nat.pow_mul,Nat.mul_comm]
  rw [← card]
  refine hc.card_le_two_pow_of_distinguishable Schedule.input ?_ ?_ hb
  · intro f
    obtain ⟨ha,hl,_⟩ := Schedule.input_spec (by omega) f
    exact ⟨ha.mono (by omega),hl.mono hs hk hv⟩
  · intro f g hne
    have ha := Schedule.stale_probe (m := m) (n := n) (by omega)
    exact ⟨Schedule.probe g,(ha f g).mono hd,(ha g g).mono hd,fun h =>
      hne ((Schedule.probe_iff hi hm f g).mp (h.mpr ((Schedule.probe_iff hi hm g g).mpr rfl)))⟩

end IsolationMonitoring.Optimal.Blind
