module

public import IsolationMonitoring.Monitoring.Optimal.Blind.Order
public import IsolationMonitoring.Monitoring.Optimal.Blind.Slots
public import IsolationMonitoring.Monitoring.Optimal.Blind.Wide
public import IsolationMonitoring.Monitoring.Staleness.Serial
public import IsolationMonitoring.Monitoring.Optimal.Size

/-!
# Three-key gap inputs

`input` uses three data keys. An anchor read fixes the first position of the
probe. Relay transactions keep a known version of the last probe key in the
staleness window. `input_spec` proves the input properties. `stale_probe` proves
the depth-two property for every positive length. `si_probe_eq` proves the SI
direction of the probe test. `probe_iff` proves the exact SI and SER probe test,
and `needsBits_narrow` gives a linear lower bound with three keys and two sessions.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind.Narrow

open History Staleness
open OnlineChecker

variable {n i j k v : ℕ} {f g : Fin n → Bool}

/-- Session 0 writes value zero at the three data keys. -/
def initial : Arrival ℕ ℕ := ⟨0,Wide.batch [] [0,1,2] 0 0⟩

/-- Session 1 reads the initial value at key zero. -/
def anchor : Arrival ℕ ℕ := ⟨1,Wide.batch [0] [] 0 0⟩

/-- Session 0 reads the preceding value at the two keys different from the gap key
and writes the next value at all three data keys. -/
def row (f : Fin n → Bool) (i : ℕ) : Arrival ℕ ℕ :=
  let k := Slots.letter f i
  ⟨0,Wide.batch ([0,1,2].erase k) [0,1,2] i (i+1)⟩

/-- The input contains the session 0 initial writer, the session 1 anchor read,
and the `n` session 0 rows. -/
def input (f : Fin n → Bool) : List (Arrival ℕ ℕ) :=
  initial :: anchor :: (List.range n).map (row f)

/-- Session 1 writes a fresh value at the gap key. -/
def put (g : Fin n → Bool) (i : ℕ) : Arrival ℕ ℕ :=
  ⟨1,Wide.batch [] [Slots.letter g i] 0 (n+1+i)⟩

/-- Session 0 reads value `n` of key `c` when `i = 0`, then reads the previous
relay value for later `i`, and writes the next relay value. -/
def relay (n c i : ℕ) : Arrival ℕ ℕ :=
  ⟨0,Wide.batch [c] [c] (if i = 0 then n else 2*n+i) (2*n+1+i)⟩

/-- Session 1 reads the last relay value. -/
def check (n c : ℕ) : Arrival ℕ ℕ := ⟨1,Wide.batch [c] [] (3*n) 0⟩

/-- The probe starts with a relay and alternates puts with relays, then checks
the last relay value. -/
def probe (g : Fin n → Bool) : List (Arrival ℕ ℕ) :=
  let c := Slots.letter g (n-1)
  [relay n c 0] ++
    (List.range n).flatMap (fun i =>
      [put g i] ++ if i+1 < n then [relay n c (i+1)] else []) ++ [check n c]

private def core (g : Fin n → Bool) (p : ℕ) : List (Arrival ℕ ℕ) :=
  let c := Slots.letter g (n-1)
  [relay n c 0] ++
    (List.range p).flatMap (fun i =>
      [put g i] ++ if i+1 < n then [relay n c (i+1)] else [])

private theorem core_step (g : Fin n → Bool) (p : ℕ) :
    core g (p+1) = core g p ++ [put g p] ++
      if p+1 < n then [relay n (Slots.letter g (n-1)) (p+1)] else [] := by
  simp [core,List.range_succ,List.flatMap_cons,List.append_assoc]

private theorem core_end (g : Fin n → Bool) :
    core g n ++ [check n (Slots.letter g (n-1))] = probe g := by
  rfl

private theorem initial_write (k : ℕ) :
    initial.txn.lastWrite k = if k < 3 then some 0 else none := by
  by_cases h : k < 3
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> rfl
  · have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    have h2 : k ≠ 2 := by omega
    simp [initial,Wide.batch_write,h,h0,h1,h2]

private theorem initial_versions (k : ℕ) (hk : k < 3) :
    versions [initial] k = [0] := by
  simp [versions,List.filterMap,initial_write,hk]

private theorem letters (f : Fin n → Bool) (i : ℕ) :
    Slots.letter f i = 0 ∨ Slots.letter f i = 1 ∨ Slots.letter f i = 2 := by
  have h := Slots.letter_lt f i
  omega

private theorem row_write (f : Fin n → Bool) (i k : ℕ) :
    (row f i).txn.lastWrite k = if k < 3 then some (i+1) else none := by
  by_cases hk : k < 3
  · have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases h with rfl | rfl | rfl <;> simp [row,Wide.batch_write]
  · have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    have h2 : k ≠ 2 := by omega
    simp [row,Wide.batch_write,hk,h0,h1,h2]

private theorem row_read (f : Fin n → Bool) (i : ℕ) (x : ℕ × ℕ) :
    x ∈ (row f i).txn.extReads ↔ x.1 < 3 ∧ x.1 ≠ Slots.letter f i ∧ x.2 = i := by
  rcases x with ⟨k,v⟩
  rcases letters f i with e | e | e <;>
    simp [row,e,(Wide.batch_ok _ _ _ _).2] <;> omega

private theorem put_write (g : Fin n → Bool) (i k : ℕ) :
    (put g i).txn.lastWrite k =
      if k = Slots.letter g i then some (n+1+i) else none := by
  simp [put,Wide.batch_write]

private theorem relay_read (n c i : ℕ) :
    (relay n c i).txn.extReads = [(c,if i = 0 then n else 2*n+i)] := by
  exact (Wide.batch_ok _ _ _ _).2

private theorem relay_write (n c i k : ℕ) :
    (relay n c i).txn.lastWrite k = if k = c then some (2*n+1+i) else none := by
  simp [relay,Wide.batch_write]

private theorem check_read (n c : ℕ) :
    (check n c).txn.extReads = [(c,3*n)] := by
  exact (Wide.batch_ok _ _ _ _).2

private def rows (f : Fin n → Bool) (p : ℕ) :=
  initial :: anchor :: (List.range p).map (row f)

private theorem rows_step (f : Fin n → Bool) (p : ℕ) :
    rows f (p+1) = rows f p ++ [row f p] := by
  simp [rows,List.range_succ]

private theorem rows_value {a : Arrival ℕ ℕ} (h : a ∈ rows f i)
    (he : a.txn.lastWrite k = some v) : v ≤ i := by
  rcases List.mem_cons.mp h with rfl | h
  · rw [initial_write] at he
    split at he <;> simp_all
    omega
  rcases List.mem_cons.mp h with rfl | h
  · simp [anchor] at he
    contradiction
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  rw [row_write] at he
  split at he
  · exact Option.some.inj he ▸ List.mem_range.mp hp
  · contradiction

private theorem rows_ok (f : Fin n → Bool) (i : ℕ) :
    (ofTrace (rows f i)).Differentiated ∧ (ofTrace (rows f i)).IntConsistent := by
  induction i with
  | zero =>
    change (ofTrace [initial,anchor]).Differentiated ∧
      (ofTrace [initial,anchor]).IntConsistent
    decide
  | succ i ih =>
    rw [rows_step,differentiated_ofTrace_concat_iff,intConsistent_ofTrace_concat_iff]
    refine ⟨⟨ih.1,?_⟩,ih.2,?_⟩
    · intro a ha k v he
      have hv := rows_value ha he
      rw [row_write]
      split <;> simp
      omega
    · exact (Wide.batch_ok _ _ _ _).1

private theorem rows_fresh (f : Fin n → Bool) (i : ℕ) :
    Fresh 1 (rows f i) ∧ ∀ k < 3, i = 0 ∨ i ∈ (versions (rows f i) k).take 1 := by
  induction i with
  | zero =>
    refine ⟨fresh_concat.mpr ⟨fresh_concat.mpr ⟨fresh_nil _, by decide⟩, by
      decide⟩, ?_⟩
    intro k hk
    have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases h with rfl | rfl | rfl <;>
      simp [rows,versions,initial,anchor,Wide.batch]
  | succ i ih =>
    obtain ⟨hf,hl⟩ := ih
    rw [rows_step]
    refine ⟨fresh_concat.mpr ⟨hf, ?_⟩, ?_⟩
    · intro x hx
      rcases x with ⟨xk,xv⟩
      obtain ⟨hk,hn,hi⟩ := (row_read f i (xk,xv)).mp hx
      change xv = i at hi
      subst xv
      by_cases hz : i = 0
      · subst i
        rw [show rows f 0 = [initial] ++ [anchor] by rfl, versions_concat]
        simp [anchor,Wide.batch_write]
        have h : xk = 0 ∨ xk = 1 ∨ xk = 2 := by omega
        rcases h with rfl | rfl | rfl <;>
          rw [initial_versions] <;> simp
      · have hv := hl _ hk
        exact hv.resolve_left hz
    · intro k hk
      rw [versions_concat,row_write]
      simp [hk]

/-- The input is in `stale 1`, uses three keys, two sessions and values below
`n+1`, and satisfies SER. -/
theorem input_spec (f : Fin n → Bool) :
    Admissible.stale 1 (input f) ∧ NamesBelow 2 3 (n+1) (input f) ∧
      ofTrace (input f) ⊨ .ser := by
  have ho := rows_ok f n
  have hf := rows_fresh f n
  have he : rows f n = input f := by simp [rows,input]
  have bound (r w : List ℕ) (a b : ℕ) (hr : ∀ k ∈ r, k < 3)
      (hw : ∀ k ∈ w, k < 3) (ha : a < n+1) (hb : b < n+1) :
      ∀ o ∈ (Wide.batch r w a b).ops, o.key < 3 ∧ o.val < n+1 := by
    intro o ho
    rcases List.mem_append.mp ho with h | h <;>
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    · exact ⟨hr k hk,ha⟩
    · exact ⟨hw k hk,hb⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← he]
    exact Admissible.stale_iff.mpr ⟨ho.1,ho.2,hf.1⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [initial,Wide.batch]
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [anchor,Wide.batch]
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have hi' := List.mem_range.mp hi
    refine ⟨by simp [row],fun o ho => ?_⟩
    rcases letters f i with e | e | e
    · simpa [row,e] using
        (bound ([0,1,2].erase 0) [0,1,2] i (i+1)
          (by simp) (by simp) (by omega) (by omega) o
          (by simpa [row,e] using ho))
    · simpa [row,e] using
        (bound ([0,1,2].erase 1) [0,1,2] i (i+1)
          (by simp) (by simp) (by omega) (by omega) o
          (by simpa [row,e] using ho))
    · simpa [row,e] using
        (bound ([0,1,2].erase 2) [0,1,2] i (i+1)
          (by simp) (by simp) (by omega) (by omega) o
          (by simpa [row,e] using ho))
  · rw [← he]
    exact sat_of_fresh_one .ser ho.1 hf.1

private theorem input_latest (f : Fin n → Bool) (hn : 1 ≤ n) (k : ℕ) (hk : k < 3) :
    n ∈ (versions (input f) k).take 2 := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have he : input f = rows f p ++ [row f p] := by
    simp [input,rows,List.range_succ]
  rw [he,versions_concat,row_write]
  simp [hk]

private theorem input_latest_one (f : Fin n → Bool) (hn : 1 ≤ n) (k : ℕ) (hk : k < 3) :
    n ∈ (versions (input f) k).take 1 := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have he : input f = rows f p ++ [row f p] := by
    simp [input,rows,List.range_succ]
  rw [he,versions_concat,row_write]
  simp [hk]

private theorem core_latest (f g : Fin n → Bool) (_hn : 1 ≤ n) {p : ℕ}
    (hp : p < n) :
    2*n+1+p ∈
      (versions (input f ++ core g p) (Slots.letter g (n-1))).take 1 := by
  induction p with
  | zero =>
    have hc : core g 0 = [relay n (Slots.letter g (n-1)) 0] := by
      simp [core]
    rw [hc,versions_concat,relay_write]
    simp
  | succ p ih =>
    have hpn : p+1 < n := hp
    have hi := ih (by omega)
    rw [core_step]
    simp only [ite_eq_left hpn]
    rw [← List.append_assoc,← List.append_assoc,versions_concat,versions_concat]
    simp [relay_write]

private theorem relay_value (n c i : ℕ) :
    (relay n c i).txn.extReads = [(c,if i = 0 then n else 2*n+i)] := by
  exact (Wide.batch_ok _ _ _ _).2

private theorem mem_take_two_cons {x y : ℕ} {l : List ℕ}
    (h : x ∈ (l.take 1)) : x ∈ (y :: l).take 2 := by
  cases l with
  | nil => simp at h
  | cons z zs => simp at h ⊢; simp [h]

private theorem mem_take_one_two {x : ℕ} {l : List ℕ}
    (h : x ∈ l.take 1) : x ∈ l.take 2 := by
  cases l with
  | nil => simp at h
  | cons z zs => simp at h ⊢; simp [h]

private theorem put_preserves_window (f g : Fin n → Bool) (p : ℕ)
    {x : ℕ} (h : x ∈ (versions (input f ++ core g p)
      (Slots.letter g (n-1))).take 1) :
    x ∈ (versions (input f ++ core g p ++ [put g p])
      (Slots.letter g (n-1))).take 2 := by
  rw [versions_concat,put_write]
  by_cases he : Slots.letter g (n-1) = Slots.letter g p
  · rw [ite_eq_left he]
    change x ∈ ((n+1+p) :: versions (input f ++ core g p)
      (Slots.letter g (n-1))).take 2
    exact mem_take_two_cons h
  · rw [ite_eq_right he]
    simp only [Option.toList_none,List.nil_append]
    exact mem_take_one_two h

private theorem core_mem {a : Arrival ℕ ℕ} (g : Fin n → Bool) (p : ℕ)
    (ha : a ∈ core g p) :
    a = relay n (Slots.letter g (n-1)) 0 ∨
      ∃ i < p, a = put g i ∨
        (i+1 < n ∧ a = relay n (Slots.letter g (n-1)) (i+1)) := by
  simp [core] at ha
  rcases ha with rfl | ⟨i,hi,ha⟩
  · exact .inl rfl
  · refine .inr ⟨i,hi,?_⟩
    simpa [List.mem_append] using ha

private theorem old_ne_put (f g : Fin n → Bool) (p : ℕ) (hp : p < n)
    {a : Arrival ℕ ℕ} (ha : a ∈ input f ++ core g p) (k : ℕ) :
    a.txn.lastWrite k ≠ some (n+1+p) := by
  rcases List.mem_append.mp ha with ha | ha
  · intro he
    have hv := (input_spec f).2.1.of_lastWrite ha he
    omega
  rcases core_mem g p ha with rfl | ⟨i,hi,h⟩
  · intro he
    rw [relay_write] at he
    split at he <;> simp_all
    omega
  rcases h with rfl | ⟨hpn,rfl⟩
  · intro he
    rw [put_write] at he
    split at he <;> simp_all
  · intro he
    rw [relay_write] at he
    split at he <;> simp_all
    omega

private theorem append_put (f g : Fin n → Bool) (p : ℕ) (hp : p < n)
    {l : List (Arrival ℕ ℕ)} (hl : l = input f ++ core g p)
    (ha : Admissible.stale 2 l) {x : ℕ}
    (hx : x ∈ (versions l (Slots.letter g (n-1))).take 1) :
    Admissible.stale 2 (l ++ [put g p]) ∧
      x ∈ (versions (l ++ [put g p]) (Slots.letter g (n-1))).take 2 := by
  rw [Admissible.stale_iff,differentiated_ofTrace_concat_iff,
    intConsistent_ofTrace_concat_iff,fresh_concat]
  refine ⟨⟨⟨ha.1.1,?_⟩,⟨ha.1.2.1,(Wide.batch_ok _ _ _ _).1⟩,ha.2,?_⟩,?_⟩
  · intro a h k v he
    rw [put_write]
    split
    · intro he'
      have hprefix : a ∈ input f ++ core g p := by simpa [hl] using h
      apply old_ne_put f g p hp
        hprefix k
      exact he.trans he'.symm
    · simp
  · simp [put,Wide.batch_ok]
  · have hx' : x ∈ (versions (input f ++ core g p)
        (Slots.letter g (n-1))).take 1 := by simpa [hl] using hx
    rw [hl]
    exact put_preserves_window f g p hx'

private theorem old_ne_relay (f g : Fin n → Bool) (hn : 1 ≤ n) (p : ℕ)
    (_hp : p+1 < n) {a : Arrival ℕ ℕ}
    (ha : a ∈ input f ++ core g p ++ [put g p]) (k : ℕ) :
    a.txn.lastWrite k ≠ some (2*n+1+(p+1)) := by
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · intro he
      have hv := (input_spec f).2.1.of_lastWrite ha he
      omega
    rcases core_mem g p ha with rfl | ⟨i,hi,h⟩
    · intro he
      rw [relay_write] at he
      split at he <;> simp_all
    rcases h with rfl | ⟨hpn,rfl⟩
    · intro he
      rw [put_write] at he
      split at he <;> simp_all
      omega
    · intro he
      rw [relay_write] at he
      split at he <;> simp_all
  · rw [List.mem_singleton.mp ha,put_write]
    split <;> simp
    omega

private theorem append_relay (f g : Fin n → Bool) (hn : 1 ≤ n) (p : ℕ)
    (hp : p+1 < n) {l : List (Arrival ℕ ℕ)}
    (hl : l = input f ++ core g p ++ [put g p])
    (ha : Admissible.stale 2 l)
    (hx : 2*n+1+p ∈ (versions l (Slots.letter g (n-1))).take 2) :
    Admissible.stale 2 (l ++ [relay n (Slots.letter g (n-1)) (p+1)]) ∧
      2*n+1+(p+1) ∈
        (versions (l ++ [relay n (Slots.letter g (n-1)) (p+1)])
          (Slots.letter g (n-1))).take 2 := by
  rw [Admissible.stale_iff,differentiated_ofTrace_concat_iff,
    intConsistent_ofTrace_concat_iff,fresh_concat]
  refine ⟨⟨⟨ha.1.1,?_⟩,⟨ha.1.2.1,(Wide.batch_ok _ _ _ _).1⟩,ha.2,?_⟩,?_⟩
  · intro a h k v he
    rw [relay_write]
    split
    · intro he'
      have hprefix : a ∈ input f ++ core g p ++ [put g p] := by
        simpa [hl] using h
      apply old_ne_relay f g hn p hp hprefix k
      exact he.trans he'.symm
    · simp
  · simpa [relay_value,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hx
  · rw [versions_concat,relay_write]
    simp

private theorem extension (f g : Fin n → Bool) (hn : 1 ≤ n) (p : ℕ) (hp : p ≤ n) :
    Admissible.stale 2 (input f ++ core g p) ∧
      (p < n → 2*n+1+p ∈
        (versions (input f ++ core g p) (Slots.letter g (n-1))).take 2) := by
  induction p with
  | zero =>
    let c := Slots.letter g (n-1)
    have ha := (input_spec f).1.mono (by decide : 1 ≤ 2)
    have hc : c < 3 := Slots.letter_lt g (n-1)
    have hv := input_latest f hn c hc
    change Admissible.stale 2 (input f ++ [relay n c 0]) ∧
      (0 < n → 2*n+1 ∈
        (versions (input f ++ [relay n c 0]) c).take 2)
    rw [Admissible.stale_iff,differentiated_ofTrace_concat_iff,
      intConsistent_ofTrace_concat_iff,fresh_concat]
    refine ⟨⟨⟨ha.1.1,?_⟩,⟨ha.1.2.1,(Wide.batch_ok _ _ _ _).1⟩,ha.2,?_⟩,?_⟩
    · intro a h k v he
      have hb := (input_spec f).2.1.of_lastWrite h he
      rw [relay_write]
      split <;> simp
      omega
    · simpa [relay_value] using hv
    · rw [versions_concat,relay_write]
      simp
  | succ p ih =>
    have hp' : p < n := by omega
    have hi := ih (by omega)
    have hlatest := core_latest f g hn hp'
    have hput := append_put f g p hp' (l := input f ++ core g p) rfl hi.1 hlatest
    rw [core_step]
    by_cases hlast : p+1 < n
    · simp only [ite_eq_left hlast]
      have hrelay := append_relay f g hn p hlast
        (l := input f ++ core g p ++ [put g p]) rfl hput.1 hput.2
      refine ⟨?_,?_⟩
      · simpa [List.append_assoc] using hrelay.1
      · intro _
        simpa [List.append_assoc] using hrelay.2
    · simp only [ite_eq_right hlast]
      refine ⟨?_,?_⟩
      · simpa [List.append_assoc] using hput.1
      · omega

private theorem core_check (f g : Fin n → Bool) (hn : 1 ≤ n) :
    Admissible.stale 2 (input f ++ core g n) ∧
      3*n ∈ (versions (input f ++ core g n) (Slots.letter g (n-1))).take 2 := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have ha := extension f g (by omega) p (by omega)
  have hl := core_latest f g (by omega) (by omega : p < p+1)
  have hp := append_put f g p (by omega) (l := input f ++ core g p) rfl ha.1 hl
  have hv : 3*(p+1) = 2*(p+1)+1+p := by omega
  refine ⟨?_,?_⟩
  · simpa [core_step,show ¬ p+1 < p+1 by omega,List.append_assoc] using hp.1
  · rw [hv]
    simpa [core_step,show ¬ p+1 < p+1 by omega,List.append_assoc] using hp.2

/-- For a positive length, every input and its three-key relay probe belongs to `stale 2`. -/
theorem stale_probe (hn : 1 ≤ n) (f g : Fin n → Bool) :
    Admissible.stale 2 (input f ++ probe g) := by
  have hc := core_check f g hn
  have hcheck : Admissible.stale 2
      ((input f ++ core g n) ++ [check n (Slots.letter g (n-1))]) := by
    rw [Admissible.stale_iff,differentiated_ofTrace_concat_iff,
      intConsistent_ofTrace_concat_iff,fresh_concat]
    refine ⟨⟨hc.1.1.1,?_⟩,⟨hc.1.1.2.1,(Wide.batch_ok _ _ _ _).1⟩,hc.1.2,?_⟩
    · simp [check,Wide.batch_write]
    · simpa [check_read] using hc.2
  simpa [core_end,List.append_assoc] using hcheck

private abbrev hist (f g : Fin n → Bool) := ofTrace (input f ++ probe g)
private abbrev R (i : ℕ) : TxnId := ⟨0,i⟩
private abbrev P (i : ℕ) : TxnId := ⟨1,i+1⟩
private abbrev A : TxnId := ⟨1,0⟩
private def Q (n i : ℕ) : TxnId := ⟨0,n+1+i⟩
private def C (n : ℕ) : TxnId := ⟨1,n+1⟩

private def base (f : Fin n → Bool) : List (Arrival ℕ ℕ) :=
  initial :: (List.range n).map (row f)

private def zeroCore (g : Fin n → Bool) : List (Arrival ℕ ℕ) :=
  let c := Slots.letter g (n-1)
  [relay n c 0] ++
    (List.range n).flatMap (fun i =>
      if i+1 < n then [relay n c (i+1)] else [])

private theorem flat_bound {α : Type} (h : ℕ → α) (q : ℕ) (l : List ℕ)
    (hl : ∀ i ∈ l, i < q) :
    l.flatMap (fun i => if i+1 < q+1 then [h (i+1)] else []) =
      l.map (fun i => h (i+1)) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hi : i < q := hl i (by simp)
    have htail : ∀ j ∈ l, j < q := fun j hj => hl j (by simp [hj])
    simp only [List.flatMap_cons,List.map_cons]
    rw [ite_eq_left (by omega)]
    rw [ih htail]
    rfl

private theorem shift_map {α : Type} (h : ℕ → α) (p : ℕ) :
    [h 0] ++ (List.range p).map (fun i => h (i+1)) =
      (List.range (p+1)).map h := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hi := congrArg (fun l => l ++ [h (p+1)]) ih
    simpa [List.range_succ,List.map_append,List.map_singleton,List.append_assoc] using hi

private theorem range_shift {α : Type} (h : ℕ → α) (p : ℕ) :
    [h 0] ++ (List.range (p+1)).flatMap (fun i =>
      if i+1 < p+1 then [h (i+1)] else []) =
      (List.range (p+1)).map h := by
  rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
  have hf := flat_bound h p (List.range p) (by
    intro i hi
    exact List.mem_range.mp hi)
  rw [hf]
  simpa [List.range_succ] using shift_map h p

private theorem zeroCore_eq (hn : 1 ≤ n) (g : Fin n → Bool) :
    zeroCore g = (List.range n).map (fun i => relay n (Slots.letter g (n-1)) i) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa [zeroCore] using range_shift
    (fun i => relay (p+1) (Slots.letter g p) i) p

private theorem flat_zero (g : Fin n → Bool) :
    (List.flatMap (fun i => [put g i] ++
      if i+1 < n then [relay n (Slots.letter g (n-1)) (i+1)] else [])
      (List.range n)).filter (fun a => a.sid = 0) =
    List.flatMap (fun i => if i+1 < n then
      [relay n (Slots.letter g (n-1)) (i+1)] else []) (List.range n) := by
  induction List.range n with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons,List.filter_append]
    rw [ih]
    by_cases h : i+1 < n <;> simp [put,relay,h]

private theorem flat_one (g : Fin n → Bool) :
    (List.flatMap (fun i => [put g i] ++
      if i+1 < n then [relay n (Slots.letter g (n-1)) (i+1)] else [])
      (List.range n)).filter (fun a => a.sid = 1) =
    List.map (put g) (List.range n) := by
  induction List.range n with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons,List.filter_append]
    rw [ih]
    by_cases h : i+1 < n <;> simp [put,relay,h]

private theorem filter_core (g : Fin n → Bool) :
    (probe g).filter (fun a => a.sid = 0) = zeroCore g := by
  simp only [probe]
  rw [List.filter_append,List.filter_append,flat_zero]
  simp [zeroCore,relay,check]

private theorem filter_puts (g : Fin n → Bool) :
    (probe g).filter (fun a => a.sid = 1) =
      (List.range n).map (put g) ++ [check n (Slots.letter g (n-1))] := by
  simp only [probe]
  rw [List.filter_append,List.filter_append,flat_one]
  simp [relay,check]

private theorem input_zero (f : Fin n → Bool) :
    (input f).filter (fun a => a.sid = 0) = base f := by
  simp [input,base,initial,anchor,row]

private theorem input_one (f : Fin n → Bool) :
    (input f).filter (fun a => a.sid = 1) = [anchor] := by
  simp [input,anchor,initial,row]

private def merge (f : Fin n → Bool) (p : ℕ) : List (Arrival ℕ ℕ) :=
  initial :: anchor :: (List.range p).flatMap (fun i => [put f i, row f i])

private theorem merge_step (f : Fin n → Bool) (p : ℕ) :
    merge f (p+1) = merge f p ++ [put f p] ++ [row f p] := by
  simp [merge,List.range_succ,List.flatMap_cons,List.append_assoc]

private theorem merge_latest (f : Fin n → Bool) (p : ℕ) (hp : p ≤ n) (k : ℕ)
    (hk : k < 3) : p ∈ (versions (merge f p) k).take 1 := by
  induction p with
  | zero =>
    rw [show merge f 0 = [initial] ++ [anchor] by rfl,versions_concat]
    have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases h with rfl | rfl | rfl <;>
      simp [anchor,versions,initial,Wide.batch_write]
  | succ p ih =>
    rw [merge_step,versions_concat,versions_concat,row_write]
    simp [hk]

private theorem merge_fresh (f : Fin n → Bool) (p : ℕ) (hp : p ≤ n) :
    Fresh 1 (merge f p) ∧
      ∀ k < 3, p ∈ (versions (merge f p) k).take 1 := by
  induction p with
  | zero =>
    refine ⟨?_,?_⟩
    · change Fresh 1 ([initial] ++ [anchor])
      rw [fresh_concat]
      refine ⟨OnlineChecker.fresh_of_extReads_eq_nil
        (by simp [initial,Wide.batch_ok]),?_⟩
      rw [show anchor.txn.extReads = [(0,0)] by exact (Wide.batch_ok [0] [] 0 0).2]
      simp [initial_versions 0 (by decide)]
    · intro k hk
      exact merge_latest f 0 (by omega) k hk
  | succ p ih =>
    obtain ⟨hprev,hlatest⟩ := ih (by omega)
    have hput : Fresh 1 (merge f p ++ [put f p]) := by
      rw [fresh_concat]
      refine ⟨hprev,?_⟩
      simp [put,Wide.batch_ok]
    rw [merge_step]
    have hrow : Fresh 1 ((merge f p ++ [put f p]) ++ [row f p]) := by
      apply fresh_concat.mpr
      refine ⟨hput,?_⟩
      intro kv hkv
      obtain ⟨k,v⟩ := kv
      obtain ⟨hk,hne,hv⟩ := (row_read f p (k,v)).mp hkv
      change v = p at hv
      subst v
      rw [versions_concat,put_write]
      simp [hne,hlatest k hk]
    refine ⟨hrow,?_⟩
    intro k hk
    have h := merge_latest f (p+1) (by omega) k hk
    rw [merge_step] at h
    exact h

private def serial (f : Fin n → Bool) : List (Arrival ℕ ℕ) :=
  merge f n ++
    (List.range n).map (fun i => relay n (Slots.letter f (n-1)) i) ++
    [check n (Slots.letter f (n-1))]

private theorem serial_fresh (f : Fin n → Bool) (hn : 1 ≤ n) :
    Fresh 1 (serial f) := by
  have hm := (merge_fresh f n le_rfl).1
  have hc : Slots.letter f (n-1) < 3 := Slots.letter_lt f (n-1)
  have hrel (p : ℕ) (hp : p ≤ n) :
      Fresh 1 (merge f n ++ (List.range p).map
        (fun i => relay n (Slots.letter f (n-1)) i)) ∧
      (0 < p → 2*n+1+(p-1) ∈
        (versions (merge f n ++ (List.range p).map
          (fun i => relay n (Slots.letter f (n-1)) i))
          (Slots.letter f (n-1))).take 1) := by
    induction p with
    | zero =>
      simp only [List.range_zero,List.map_nil,List.append_nil]
      exact ⟨hm,fun h => by omega⟩
    | succ p ih =>
      obtain ⟨hf,hv⟩ := ih (by omega)
      rw [List.range_succ,List.map_append,List.map_singleton,← List.append_assoc]
      refine ⟨fresh_concat.mpr ⟨hf,?_⟩,?_⟩
      · intro kv hkv
        rw [relay_read] at hkv
        simp only [List.mem_singleton] at hkv
        rcases hkv with rfl
        by_cases hp0 : p = 0
        · subst p
          have hlatest := merge_latest f n le_rfl _ hc
          simpa using hlatest
        · have hlatest := hv (by omega)
          simp [hp0]
          convert hlatest using 1
          omega
      · intro _
        rw [versions_concat,relay_write]
        simp
  have hrel' := hrel n le_rfl
  change Fresh 1
    ((merge f n ++ (List.range n).map
      (fun i => relay n (Slots.letter f (n-1)) i)) ++
      [check n (Slots.letter f (n-1))])
  rw [fresh_concat]
  refine ⟨hrel'.1,?_⟩
  intro kv hkv
  obtain ⟨k,v⟩ := kv
  rw [check_read] at hkv
  simp only [List.mem_singleton] at hkv
  obtain ⟨rfl,rfl⟩ := hkv
  have hv := hrel'.2 (by omega)
  convert hv using 1
  omega

private theorem filter_zero (f g : Fin n → Bool) :
    (input f ++ probe g).filter (fun a => a.sid = 0) = base f ++ zeroCore g := by
  rw [List.filter_append]
  rw [input_zero,filter_core]

private theorem filter_one (f g : Fin n → Bool) :
    (input f ++ probe g).filter (fun a => a.sid = 1) =
      anchor :: (List.range n).map (put g) ++ [check n (Slots.letter g (n-1))] := by
  rw [List.filter_append]
  rw [input_one,filter_puts]
  rfl

private theorem merge_filter_zero_aux (f : Fin n → Bool) (p : ℕ) :
    (merge f p).filter (fun a => a.sid = 0) =
      initial :: (List.range p).map (row f) := by
  induction p with
  | zero => simp [merge,initial,anchor]
  | succ p ih =>
    rw [merge_step,List.filter_append]
    simp [ih,List.range_succ,List.map_append,put,row]

private theorem merge_filter_one_aux (f : Fin n → Bool) (p : ℕ) :
    (merge f p).filter (fun a => a.sid = 1) =
      anchor :: (List.range p).map (put f) := by
  induction p with
  | zero => simp [merge,initial,anchor]
  | succ p ih =>
    rw [merge_step,List.filter_append]
    simp [ih,List.range_succ,List.map_append,put,row]

private theorem serial_filter_zero (hn : 1 ≤ n) (f : Fin n → Bool) :
    (serial f).filter (fun a => a.sid = 0) = base f ++ zeroCore f := by
  simp only [serial,List.filter_append]
  rw [merge_filter_zero_aux]
  simp [base]
  rw [zeroCore_eq hn]
  have hr : (List.map (fun i => relay n (Slots.letter f (n-1)) i)
      (List.range n)).filter (fun a => a.sid = 0) =
      (List.range n).map (fun i => relay n (Slots.letter f (n-1)) i) := by
    simp [relay]
  have hc : ([check n (Slots.letter f (n-1))]).filter
      (fun a => a.sid = 0) = [] := by simp [check]
  rw [hr,hc,List.append_nil]

private theorem serial_filter_one (f : Fin n → Bool) :
    (serial f).filter (fun a => a.sid = 1) =
      anchor :: (List.range n).map (put f) ++ [check n (Slots.letter f (n-1))] := by
  simp only [serial,List.filter_append]
  rw [merge_filter_one_aux]
  simp [relay,check,List.filter_map,Function.comp_def]

private theorem serial_sessions (hn : 1 ≤ n) (f : Fin n → Bool) (s : ℕ) :
    (ofTrace (input f ++ probe f)).session s =
      (ofTrace (serial f)).session s := by
  rw [session_ofTrace,session_ofTrace]
  by_cases hs0 : s = 0
  · subst s
    rw [filter_zero f f,serial_filter_zero hn]
  by_cases hs1 : s = 1
  · subst s
    rw [filter_one f f,serial_filter_one]
  have h0 : 0 ≠ s := Ne.symm hs0
  have h1 : 1 ≠ s := Ne.symm hs1
  have ho : ∀ a ∈ input f ++ probe f, a.sid = 0 ∨ a.sid = 1 := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl rfl
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr (by simp [anchor])
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact Or.inl rfl
    · rw [← core_end f] at ha
      rcases List.mem_append.mp ha with ha | ha
      · rcases core_mem f n ha with rfl | ⟨i,hi,h⟩
        · exact Or.inl (by simp [relay])
        rcases h with rfl | ⟨h,rfl⟩
        · exact Or.inr (by simp [put])
        · exact Or.inl (by simp [relay])
      · rw [List.mem_singleton.mp ha]
        exact Or.inr rfl
  have hs : ∀ a ∈ serial f, a.sid = 0 ∨ a.sid = 1 := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact Or.inl rfl
        rcases List.mem_cons.mp ha with rfl | ha
        · exact Or.inr rfl
        obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp ha
        simp only [List.mem_cons] at h
        rcases h with h | h
        · rw [h]
          exact Or.inr (by simp [put])
        · rcases h with h | h
          · rw [h]
            exact Or.inl (by simp [row])
          · simp at h
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
        exact Or.inl (by simp [relay])
    · rw [List.mem_singleton.mp ha]
      exact Or.inr rfl
  have ho' : (input f ++ probe f).filter (fun a => decide (a.sid = s)) = [] :=
    List.filter_eq_nil_iff.mpr (fun a ha => by
      rcases ho a ha with h | h <;> simp [h,h0,h1])
  have hs' : (serial f).filter (fun a => decide (a.sid = s)) = [] :=
    List.filter_eq_nil_iff.mpr (fun a ha => by
      rcases hs a ha with h | h <;> simp [h,h0,h1])
  rw [ho',hs']

private theorem sat_match (f : Fin n → Bool) (hn : 1 ≤ n) :
    ofTrace (input f ++ probe f) ⊨ .ser := by
  have he (s) : (ofTrace (input f ++ probe f)).session s =
      (ofTrace (serial f)).session s := serial_sessions hn f s
  have hd : (ofTrace (serial f)).Differentiated :=
    Differentiated.of_le (fun s => by rw [he]) (stale_probe hn f f).1.1
  exact Sat.of_le (fun s => by rw [he]) hd
    (sat_of_fresh_one .ser hd (serial_fresh f hn))

private theorem txn_zero (f g : Fin n → Bool) (hi : i ≤ n) :
    R i ∈ hist f g ∧ (hist f g).txn (R i) =
      ((base f)[i]'(by simp [base]; omega)).txn := by
  apply txn_ofTrace_of_getElem?
  rw [filter_zero]
  rw [List.getElem?_append_left (by simp [base]; omega)]
  exact List.getElem?_eq_getElem _

private theorem txn_one (f g : Fin n → Bool) (hi : i < n) :
    P i ∈ hist f g ∧ (hist f g).txn (P i) = (put g i).txn := by
  apply txn_ofTrace_of_getElem?
  rw [filter_one]
  change (anchor :: ((List.range n).map (put g) ++
    [check n (Slots.letter g (n-1))]))[i+1]? = some (put g i)
  rw [List.getElem?_cons_succ,List.getElem?_append_left (by simp; omega)]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  rw [List.getElem_map]
  simp [List.getElem_range]

private theorem txn_anchor (f g : Fin n → Bool) :
    A ∈ hist f g ∧ (hist f g).txn A = anchor.txn := by
  apply txn_ofTrace_of_getElem?
  rw [filter_one]
  simp

private theorem txn_relay (hn : 1 ≤ n) (f g : Fin n → Bool) (hi : i < n) :
    Q n i ∈ hist f g ∧
      (hist f g).txn (Q n i) = (relay n (Slots.letter g (n-1)) i).txn := by
  apply txn_ofTrace_of_getElem?
  change ((input f ++ probe g).filter (fun a => a.sid = 0))[n+1+i]? =
    some (relay n (Slots.letter g (n-1)) i)
  rw [filter_zero,zeroCore_eq hn]
  have hb : (base f).length = n+1 := by simp [base]
  rw [List.getElem?_append_right (by rw [hb]; omega)]
  have hs : n+1+i - (base f).length = i := by omega
  have hidx : n+1+i - (base f).length <
      (List.map (fun i => relay n (Slots.letter g (n-1)) i) (List.range n)).length := by
    simp [hb,hi]
  rw [List.getElem?_eq_getElem hidx]
  rw [List.getElem_map]
  simp [hs,List.getElem_range]

private theorem txn_check (_hn : 1 ≤ n) (f g : Fin n → Bool) :
    C n ∈ hist f g ∧ (hist f g).txn (C n) = (check n (Slots.letter g (n-1))).txn := by
  apply txn_ofTrace_of_getElem?
  change ((input f ++ probe g).filter (fun a => a.sid = 1))[n+1]? =
    some (check n (Slots.letter g (n-1)))
  rw [filter_one]
  rw [List.getElem?_append_right]
  · simp
  · simp

private theorem data (f g : Fin n → Bool) (hi : i ≤ n) (hk : k < 3) :
    ((hist f g).txn (R i)).lastWrite k = some i := by
  rw [(txn_zero f g hi).2]
  cases i with
  | zero => exact (initial_write k).trans (ite_eq_left (by omega))
  | succ i => simp [base,row_write,hk]

private theorem relay_edge (hn : 1 ≤ n) (p : ℕ)
    (hp : p+1 < n) :
    (hist f g).toAbs.wrK (Slots.letter g (n-1)) (Q n p) (Q n (p+1)) := by
  refine mem_toAbs_reads.mpr ⟨2*n+(p+1),?_,
    (writer?_eq_some_iff (stale_probe hn f g).1.1).mpr ?_⟩
  · rw [(txn_relay (n := n) (i := p+1) hn f g (by omega)).2,relay_value]
    simp
  · refine ⟨(txn_relay (n := n) (i := p) hn f g (by omega)).1,?_⟩
    rw [(txn_relay (n := n) (i := p) hn f g (by omega)).2,relay_write]
    simp
    omega

private theorem first_relay_edge (hn : 1 ≤ n) (f g : Fin n → Bool) :
    (hist f g).toAbs.wrK (Slots.letter g (n-1)) (R n) (Q n 0) := by
  refine mem_toAbs_reads.mpr ⟨n,?_,
    (writer?_eq_some_iff (stale_probe hn f g).1.1).mpr ?_⟩
  · rw [(txn_relay (n := n) (i := 0) hn f g (by omega)).2,relay_value]
    simp
  · refine ⟨(txn_zero f g le_rfl).1,?_⟩
    exact data f g le_rfl (Slots.letter_lt g (n-1))

private theorem check_edge (hn : 1 ≤ n) (f g : Fin n → Bool) :
    (hist f g).toAbs.wrK (Slots.letter g (n-1)) (Q n (n-1)) (C n) := by
  refine mem_toAbs_reads.mpr ⟨3*n,?_,
    (writer?_eq_some_iff (stale_probe hn f g).1.1).mpr ?_⟩
  · rw [(txn_check hn f g).2,check_read]
    simp
  · refine ⟨(txn_relay (n := n) (i := n-1) hn f g (by omega)).1,?_⟩
    rw [(txn_relay (n := n) (i := n-1) hn f g (by omega)).2,relay_write]
    simp
    omega

private theorem gap_key {co : TxnId → TxnId → Prop}
    (hc : IsCommitOrder .si (hist f g).toAbs co) (hi : i < n) (hj : j < n)
    (ha : co (R i) (P j)) (hb : co (P j) (R (i+1))) :
    Slots.letter f i = Slots.letter g j := by
  have hd := (stale_probe (n := n) (by omega) f g).1.1
  have hk := Slots.letter_lt g j
  by_contra hne
  have hr : (hist f g).toAbs.wrK (Slots.letter g j) (R i) (R (i+1)) := by
    refine mem_toAbs_reads.mpr ⟨i,?_,(writer?_eq_some_iff hd).mpr
      ⟨(txn_zero (n := n) f g hi.le).1,data f g hi.le hk⟩⟩
    rw [(txn_zero (n := n) f g (by omega : i+1 ≤ n)).2]
    simp only [base,List.getElem_cons_succ,List.getElem_map,List.getElem_range]
    exact (row_read _ _ _).mpr ⟨hk,Ne.symm hne,rfl⟩
  apply _root_.IsolationMonitoring.Optimal.Blind.no_middle hc hr _ _ ha hb
  · apply toAbs_writes_iff.mpr
    rw [(txn_one f g hj).2]
    apply Txn.writes_of_lastWrite (v := n+1+j)
    simp [put_write]
  · exact toAbs_writes_iff.mpr (Txn.writes_of_lastWrite (data f g (by omega) hk))

private theorem anchor_read (hn : 1 ≤ n) (f g : Fin n → Bool) :
    (hist f g).toAbs.wrK 0 (R 0) A := by
  refine mem_toAbs_reads.mpr ⟨0,?_,(writer?_eq_some_iff (stale_probe hn f g).1.1).mpr ?_⟩
  · rw [(txn_anchor f g).2]
    rw [show anchor.txn.extReads = [(0,0)] by exact (Wide.batch_ok [0] [] 0 0).2]
    simp
  · refine ⟨(txn_zero f g (by omega)).1,?_⟩
    rw [(txn_zero f g (by omega)).2]
    simpa [base] using (initial_write 0)

private theorem starts {co : TxnId → TxnId → Prop}
    (hc : IsCommitOrder .si (hist f g).toAbs co) (hn : 1 ≤ n) (hi : i < n) :
    co (R 0) (P i) := by
  have hr := anchor_read hn f g
  have := hc.strictTotal
  have hRA : co (R 0) A := hc.rel_le _ _ (.inr hr.wr)
  have hAP : co A (P i) := hc.rel_le _ _
    (.inl ⟨rfl,Nat.zero_lt_succ i,(txn_one f g hi).1⟩)
  exact IsTrans.trans _ _ _ hRA hAP

private theorem last_before_relay {co : TxnId → TxnId → Prop}
    (hc : IsCommitOrder .si (hist f g).toAbs co) (hn : 1 ≤ n) :
    co (P (n-1)) (Q n (n-1)) := by
  have hwq : (hist f g).writer? (Slots.letter g (n-1)) (3*n) =
      some (Q n (n-1)) :=
    (writer?_eq_some_iff (stale_probe hn f g).1.1).mpr
      ⟨(txn_relay (n := n) (i := n-1) hn f g (by omega)).1, by
        rw [(txn_relay (n := n) (i := n-1) hn f g (by omega)).2,relay_write]
        simp
        omega⟩
  have hr : ((hist f g).toAbs.reads (C n))[0]? =
      some (Slots.letter g (n-1),Q n (n-1)) := by
    rw [History.toAbs_reads,(txn_check hn f g).2,check_read]
    simp [History.resolve,hwq]
  have hp : (hist f g).toAbs.rel (P (n-1)) (C n) :=
    .inl ⟨rfl,by simp [C]; omega,(txn_check hn f g).1⟩
  have hpc : Premise.pc (hist f g).toAbs co (P (n-1)) (C n) 0 := by
    exact ⟨P (n-1),Relation.ReflTransGen.refl,hp⟩
  have hw : (hist f g).toAbs.Writes (P (n-1)) (Slots.letter g (n-1)) := by
    apply toAbs_writes_iff.mpr
    rw [(txn_one f g (by omega)).2]
    apply Txn.writes_of_lastWrite (v := n+1+(n-1))
    simp [put_write]
  exact hc.ax (C n) 0 (Slots.letter g (n-1)) (Q n (n-1)) (P (n-1))
    hr (by simp [P,Q]) hw (.inl hpc)

private theorem all_relays_before {co : TxnId → TxnId → Prop}
    (hc : IsCommitOrder .si (hist f g).toAbs co) (hn : 1 ≤ n)
    (hstart : co (R n) (P (n-1))) :
    ∀ r < n, co (Q n r) (P (n-1)) := by
  have := hc.strictTotal
  have hput : (hist f g).toAbs.Writes (P (n-1)) (Slots.letter g (n-1)) := by
    apply toAbs_writes_iff.mpr
    rw [(txn_one f g (by omega)).2]
    apply Txn.writes_of_lastWrite (v := n+1+(n-1))
    simp [put_write]
  have hrelay (r : ℕ) (hr : r < n) :
      (hist f g).toAbs.Writes (Q n r) (Slots.letter g (n-1)) := by
    apply toAbs_writes_iff.mpr
    rw [(txn_relay (n := n) (i := r) hn f g hr).2]
    apply Txn.writes_of_lastWrite (v := 2*n+1+r)
    simp [relay_write]
  intro r hr
  induction r with
  | zero =>
    have hnot := _root_.IsolationMonitoring.Optimal.Blind.no_middle hc
      (first_relay_edge hn f g) hput (hrelay 0 (by omega)) hstart
    by_contra hq
    exact (show P (n-1) ≠ Q n 0 by simp [P,Q])
      (Std.Trichotomous.trichotomous _ _ hnot hq)
  | succ r ih =>
    have hprev : co (Q n r) (P (n-1)) := ih (by omega)
    have hnot := _root_.IsolationMonitoring.Optimal.Blind.no_middle hc
      (relay_edge hn r (by omega)) hput (hrelay (r+1) (by omega)) hprev
    by_contra hq
    exact (show P (n-1) ≠ Q n (r+1) by simp [P,Q])
      (Std.Trichotomous.trichotomous _ _ hnot hq)

private theorem ends {co : TxnId → TxnId → Prop}
    (hc : IsCommitOrder .si (hist f g).toAbs co) (hn : 1 ≤ n)
    (hi : i+1 = n) : ¬ co (R n) (P i) := by
  subst n
  intro hstart
  have hall := all_relays_before hc (by omega) hstart i (by omega)
  have hlast := last_before_relay hc (by omega)
  have := hc.strictTotal
  exact Std.Irrefl.irrefl (r := co) _ (IsTrans.trans _ _ _ hall hlast)

private theorem forced_shift {H : History ℕ ℕ} {co : TxnId → TxnId → Prop}
    {Q : ℕ → ℕ → Prop} (cut : ℕ → ℕ) (hc : IsCommitOrder .si H.toAbs co)
    (hp : ∀ j < n, P j ∈ H) (first : 0 < n → co (R (cut 0)) (P 0))
    (last : ∀ j, j+1 = n → ¬ co (R (cut n)) (P j))
    (gap : ∀ i < n, ∀ j < n, co (R (cut i)) (P j) →
      co (P j) (R (cut (i+1))) → Q i j)
    (apart : ∀ i < n, ∀ j, j+1 < n → Q i j → ¬ Q i (j+1)) :
    ∀ i < n, Q i i := by
  have := hc.strictTotal
  let A (i : ℕ) := R (cut i)
  have advance (i j : ℕ) (hi : i < n) (hj : j+1 < n)
      (h : co (A i) (P j)) : co (A (i+1)) (P (j+1)) := by
    have he : co (P j) (P (j+1)) :=
      hc.rel_le _ _ (.inl ⟨rfl,by change j+1 < j+2; omega,hp _ (by omega)⟩)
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
    exact (show P i ≠ A (i+1) by simp [P,A,R])
      (Std.Trichotomous.trichotomous _ _ hn he)
  have h := move (i+1) i (n-(i+1)) (by omega) (by omega) he
  rw [show i+1+(n-(i+1)) = n by omega] at h
  exact last _ (by omega) h

/-- If a positive-length three-key relay probe satisfies SI, its vectors agree. -/
theorem si_probe_eq (hn : 1 ≤ n) (hs : ofTrace (input f ++ probe g) ⊨ .si) : f = g := by
  obtain ⟨co,hc⟩ := hs
  apply Slots.letter_injective
  exact forced_shift
    (Q := fun i j => Slots.letter f i = Slots.letter g j) id hc
    (fun _ hj => (txn_one f g hj).1) (fun h => starts hc hn (by omega))
    (fun _ h => ends hc hn h)
    (fun _ hi _ hj => gap_key hc hi hj)
    (fun _ _ j _ h e => Slots.letter_ne g j (h.symm.trans e))

/-- At SI and SER, a positive-length three-key relay probe succeeds exactly when its
vectors agree. -/
theorem probe_iff {I : Level} (hi : .si ≤ I) (hn : 1 ≤ n)
    (f g : Fin n → Bool) :
    ofTrace (input f ++ probe g) ⊨ I ↔ f = g :=
  ⟨fun h => si_probe_eq hn (h.mono hi),
    fun e => e ▸ (sat_match f hn).mono (Level.le_ser I)⟩

/-- If `.si ≤ I`, `2 ≤ d`, `3 ≤ K`, `2 ≤ V`, and `2 ≤ S`, each checker that
monitors `I` on all of `Admissible.stale d` needs `V - 1` bits on the
name-limited inputs. The counted inputs use session 0 and session 1. -/
theorem needsBits_narrow {d K V S : ℕ} {I : Level}
    (hi : .si ≤ I) (hd : 2 ≤ d) (hk : 3 ≤ K) (hv : 2 ≤ V) (hs : 2 ≤ S) :
    NeedsBits I (Admissible.stale d)
      (fun l => Admissible.stale d l ∧ NamesBelow S K V l) (V - 1) := by
  intro C hc b hb
  apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
  have card : Fintype.card (Fin (V-1) → Bool) = 2^(V-1) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [← card]
  refine hc.card_le_two_pow_of_distinguishable input ?_ ?_ hb
  · intro f
    obtain ⟨ha,hn,_⟩ := input_spec f
    exact ⟨ha.mono (by omega),hn.mono hs hk (by omega)⟩
  · exact fun f g hne =>
      ⟨probe g,(stale_probe (by omega) f g).mono hd,
        (stale_probe (by omega) g g).mono hd,fun h =>
          hne ((probe_iff hi (by omega) f g).mp
            (h.mpr ((probe_iff hi (by omega) g g).mpr rfl)))⟩

end IsolationMonitoring.Optimal.Blind.Narrow
