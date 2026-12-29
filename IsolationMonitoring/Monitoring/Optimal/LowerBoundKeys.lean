module

public import IsolationMonitoring.Monitoring.Optimal.LowerBound
public import IsolationMonitoring.Monitoring.OneKey.Bound
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.Ring

/-!
# One writer session and several keys

Session 0 writes `d` rounds of `K` keys in order. Each update reads the preceding version.
For each key, a permutation gives the values in the window. The other sessions can read
snapshots after the first round. Each later write gives one more choice of snapshot.

For CC through SER, the lower bounds apply to checkers correct on `Admissible.updateStale d`.
The bounds count codes for states on `SI.Within d K V S`.

* `Rounds.row_eq_snapshot` limits each full row of reads in a CC history to a snapshot.
* `Rounds.sat_matrix_iff` characterizes successful matrices for a fixed writer order.
  For `2 ≤ K`, `2 ≤ d` and at least one reader, `Rounds.card_le_snapshots_add_one` and
  `Rounds.exists_matrices` give the exact maximum, including one failure.
* `snapshots_le_two_pow` gives `(K * (d - 1) + 1) ^ (S - 1)` codes for `1 ≤ K` and `1 ≤ d ≤ V`.
* `windows_le_two_pow` gives `(Nat.factorial d) ^ K` codes for `1 ≤ K`, `1 ≤ S` and `d ≤ V`.
* `windows_snapshots_le_two_pow` gives the product under both sets of limits. An order probe
  can use one session beyond the limit for the measured prefixes.
* `windows_snapshots_add_one_le_two_pow` adds one code for a failure when `1 ≤ K`,
  `1 ≤ S` and `2 ≤ d ≤ V`. The theorem `needsBits_windows_snapshots_add_one` gives the
  corresponding lower bound in bits.
* `pow_le_two_pow_keys` gives `d ^ (K * (S - 1))` codes if `d ≤ V` and
  `(K - 1) * (S - 1) ≤ K * (d / 2)`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.LowerBound

open History OnlineChecker Staleness

variable {d K V S m : ℕ} {I : Level}

namespace Rounds

variable {π : Fin K → Equiv.Perm (Fin d)} {n k v u : ℕ}

/-- For `k < K` and `v < d`, return the permuted value. Otherwise return `v`. -/
def value (π : Fin K → Equiv.Perm (Fin d)) (k v : ℕ) : ℕ :=
  if hk : k < K then if hv : v < d then (π ⟨k, hk⟩ ⟨v, hv⟩).val else v else v

private theorem value_lt (π : Fin K → Equiv.Perm (Fin d)) (hk : k < K) (hv : v < d) :
    value π k v < d := by simp [value, hk, hv]

private theorem value_inj (hk : k < K) (hv : v < d) (hu : u < d)
    (h : value π k v = value π k u) : v = u := by
  simp [value, hk, hv, hu, Fin.val_inj] at h
  exact h

/-- The first round initializes each key. Each later round reads and updates it. -/
def write (π : Fin K → Equiv.Perm (Fin d)) (k : ℕ) : ℕ → Txn ℕ ℕ
  | 0 => ⟨[.write k (value π k 0)]⟩
  | v + 1 => ⟨[.read k (value π k v), .write k (value π k (v + 1))]⟩

/-- The first `n` writers in session 0. For `1 ≤ K`, the keys cycle from 0 through `K - 1`. -/
def chain (π : Fin K → Equiv.Perm (Fin d)) (n : ℕ) : List (Arrival ℕ ℕ) :=
  (List.range n).map fun p => ⟨0, write π (p % K) (p / K)⟩

private theorem step (π : Fin K → Equiv.Perm (Fin d)) (n : ℕ) :
    chain π (n + 1) = chain π n ++ [⟨0, write π (n % K) (n / K)⟩] := by
  simp [chain, List.range_succ]

private theorem last_write (π : Fin K → Equiv.Perm (Fin d)) (k v : ℕ) :
    (write π k v).lastWrite k = some (value π k v) := by
  cases v <;> simp [write, Txn.lastWrite, Txn.bufAux]

private theorem write_key {x : ℕ} (h : (write π k v).Writes x) : x = k := by
  cases v <;> exact List.mem_singleton.mp h

private theorem round_lt (hk : 1 ≤ K) (hn : n < d * K) : n / K < d :=
  (Nat.div_lt_iff_lt_mul hk).mpr hn

private theorem position_lt (hk : k < K) (hv : v < d) : k + K * v < d * K := by
  have h := Nat.mul_le_mul_left K hv
  rw [Nat.mul_succ, Nat.mul_comm K d] at h
  omega

private theorem coords (hk : k < K) (v : ℕ) :
    (k + K * v) % K = k ∧ (k + K * v) / K = v := by
  simp [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hk), Nat.mod_eq_of_lt hk,
    Nat.div_eq_of_lt hk]

private theorem writer_mem (π : Fin K → Equiv.Perm (Fin d)) (hk : k < K)
    (h : k + K * v < n) : ((ofTrace (chain π n)).writer? k (value π k v)).isSome := by
  refine writer?_ofTrace_isSome_iff.mpr ⟨⟨0, write π k v⟩, ?_, last_write π k v⟩
  exact List.mem_map.mpr ⟨_, List.mem_range.mpr h, by rw [(coords hk v).1, (coords hk v).2]⟩

private theorem noBlind (π : Fin K → Equiv.Perm (Fin d)) (hk : 1 ≤ K) (hn : n ≤ d * K) :
    Admissible.noBlindOverwrite (chain π n) := by
  induction n with
  | zero => exact Admissible.noBlindOverwrite_nil
  | succ n ih =>
    have hp := ih (by omega)
    have hx := Nat.mod_lt n hk
    have hy : n / K < d := round_lt hk hn
    have he := Nat.mod_add_div n K
    rw [step]
    cases h : n / K with
    | zero =>
      apply append_first hp
      intro b hb hw
      obtain ⟨p, hmem, rfl⟩ := List.mem_map.mp hb
      have := List.mem_range.mp hmem
      have := write_key hw
      have := Nat.mod_add_div p K
      rw [h, Nat.mul_zero] at he
      omega
    | succ v =>
      rw [h, Nat.mul_succ] at he
      apply append_update hp (writer_mem π hx (by omega))
      intro hw
      obtain ⟨b, hb, hw⟩ := writer?_ofTrace_isSome_iff.mp hw
      obtain ⟨p, hmem, rfl⟩ := List.mem_map.mp hb
      have hp' := List.mem_range.mp hmem
      have heq := write_key (Txn.writes_of_lastWrite hw)
      change (write π (p % K) (p / K)).lastWrite (n % K) = _ at hw
      rw [← heq, last_write] at hw
      have := value_inj hx (round_lt hk (lt_trans hp' hn)) (by omega)
        (Option.some.inj hw)
      have := Nat.mod_add_div p K
      rw [← heq, ‹p / K = v + 1›, Nat.mul_succ] at this
      omega

private theorem sid (a : Arrival ℕ ℕ) (ha : a ∈ chain π n) : a.sid = 0 := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  rfl

private theorem sid_lt (a : Arrival ℕ ℕ) (ha : a ∈ chain π n) : a.sid < 1 :=
  Nat.lt_one_iff.mpr (sid a ha)

private theorem names (π : Fin K → Equiv.Perm (Fin d)) (hk : 1 ≤ K) (hs : 1 ≤ S) :
    NamesBelow S K d (chain π (d * K)) := by
  intro a ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  have hv := round_lt hk (List.mem_range.mp hp)
  have hi := Nat.mod_lt p hk
  have := value_lt π hi hv
  refine ⟨hs, ?_⟩
  cases he : p / K with
  | zero =>
    rw [he] at this
    simp [write, hi, this]
  | succ v =>
    rw [he] at this hv
    simp [write, hi, this, value_lt π hi (Nat.lt_of_succ_lt hv)]

private theorem nodup {l : List (Arrival ℕ ℕ)} (hd : (ofTrace l).Differentiated) (k : ℕ) :
    (versions l k).Nodup := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    obtain ⟨hl, h⟩ := differentiated_ofTrace_concat_iff.mp hd
    rw [versions_concat]
    cases hv : a.txn.lastWrite k with
    | none => exact ih hl
    | some v =>
      refine List.nodup_cons.mpr ⟨?_, ih hl⟩
      intro hm
      obtain ⟨b, hb, hw⟩ := mem_versions.mp hm
      exact h b hb k v hw hv

/-- With at most `d` different values, the window contains all versions of each key. -/
private theorem within {l : List (Arrival ℕ ℕ)} (h : Admissible.noBlindOverwrite l)
    (hn : NamesBelow S K d l) (hv : d ≤ V) : SI.Within d K V S l := by
  refine ⟨⟨h, ?_⟩, hn.mono le_rfl le_rfl hv⟩
  intro p a hp kv hkv
  have hpl := (List.prefix_append p [a]).trans hp
  have hlen : (versions p kv.1).length ≤ d := by
    rw [← List.toFinset_card_of_nodup (nodup (h.of_prefix hpl).1.1 _)]
    refine (Finset.card_le_card (t := Finset.range d) ?_).trans (Finset.card_range d).le
    intro v hv'
    obtain ⟨b, hb, hw⟩ := mem_versions.mp (List.mem_toFinset.mp hv')
    exact Finset.mem_range.mpr ((hn b (hpl.subset hb)).2 _ (Txn.mem_ops_of_lastWrite hw)).2
  rw [List.take_of_length_le hlen]
  exact mem_versions.mpr (writer?_ofTrace_isSome_iff.mp (h.1.2.2 p a hp kv hkv))

/-- For `k < K` and `k < p`, the latest round of key `k` after `p` writes. -/
def latest (K p k : ℕ) := (p - 1 - k) / K

private theorem latest_iff {p : ℕ} (hk : k < K) (hp : k < p) :
    v ≤ latest K p k ↔ k + K * v < p := by
  rw [latest, Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt hk), Nat.mul_comm v K]
  omega

private theorem before {p : ℕ} (hk : k < K) (hp : k < p) : k + K * latest K p k < p :=
  (latest_iff hk hp).mp le_rfl

private theorem latest_lt {p : ℕ} (hk : k < K) (hp : k < p) (hu : p ≤ d * K) :
    latest K p k < d := by
  by_contra! h
  have := (latest_iff hk hp).mp h
  rw [Nat.mul_comm K d] at this
  omega

/-- Read the snapshot after `p ≤ d * K` writes. Each key `k` in `ks` must satisfy `k < K`
and `k < p`. -/
def read (π : Fin K → Equiv.Perm (Fin d)) (ks : List ℕ) (p : ℕ) : Txn ℕ ℕ :=
  ⟨ks.map fun k => .read k (value π k (latest K p k))⟩

private theorem reads_spec {α : Type} (ks : List α) (key val : α → ℕ) :
    let T : Txn ℕ ℕ := ⟨ks.map fun k => .read (key k) (val k)⟩
    T.writeKeys = [] ∧ T.IntConsistent ∧ T.extReads = ks.map fun k => (key k, val k) := by
  simp only [Txn.writeKeys, Txn.IntConsistent, Txn.extReads]
  induction ks with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons k ks ih =>
    simp [Txn.intConsAux, Txn.extReadsAux, Op.writeKey?, ih.2.1, ih.2.2]

private theorem read_spec (π : Fin K → Equiv.Perm (Fin d)) (ks : List ℕ) (p : ℕ) :
    (read π ks p).writeKeys = [] ∧ (read π ks p).IntConsistent ∧
      (read π ks p).extReads = ks.map fun k => (k, value π k (latest K p k)) :=
  reads_spec ks id (fun k => value π k (latest K p k))

variable {ks : Fin m → List ℕ} {P : Fin m → ℕ} {j : Fin m} {q : ℕ}

/-- After all writers arrive, each reader selects its own cut.
For a valid snapshot, `ks z` and `P z` must meet the conditions of `read`. -/
def input (π : Fin K → Equiv.Perm (Fin d)) (ks : Fin m → List ℕ) (P : Fin m → ℕ) :
    List (Arrival ℕ ℕ) :=
  chain π (d * K) ++ readers 1 (fun z => read π (ks z) (P z))

/-- For `k < K` and `k < q ≤ d * K`, session `1 + j` reads key `k` after `q` writes. -/
def probe (π : Fin K → Equiv.Perm (Fin d)) (j : Fin m) (k q : ℕ) : List (Arrival ℕ ℕ) :=
  [⟨1 + j.val, read π [k] q⟩]

/-- At the chosen snapshot, each key in the list has at least one version. -/
private def Fits (d K : ℕ) (ks : List ℕ) (p : ℕ) : Prop :=
  p ≤ d * K ∧ ∀ k ∈ ks, k < K ∧ k < p

private theorem within_readers {w : List (Arrival ℕ ℕ)} (π : Fin K → Equiv.Perm (Fin d))
    (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : d ≤ V)
    (hr : ∀ a ∈ w, a.sid < S ∧ ∃ ks p, a.txn = read π ks p ∧ Fits d K ks p) :
    SI.Within d K V S (chain π (d * K) ++ w) := by
  refine within (append_readers (noBlind π hk le_rfl) ?_)
    (namesBelow_append.mpr ⟨names π hk hs, ?_⟩) hv
  · intro a ha
    obtain ⟨-, ks, p, he, hp, hks⟩ := hr a ha
    rw [he]
    obtain ⟨hw, hc, hr'⟩ := read_spec π ks p
    refine ⟨hw, hc, ?_⟩
    rw [hr']
    intro kv hkv
    obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hkv
    obtain ⟨hi, hj⟩ := hks k hk'
    exact writer_mem π hi ((before hi hj).trans_le hp)
  · intro a ha
    obtain ⟨ha', ks, p, he, hp, hks⟩ := hr a ha
    refine ⟨ha', ?_⟩
    rw [he]
    intro o ho
    obtain ⟨k, hk', rfl⟩ := List.mem_map.mp ho
    obtain ⟨hi, hj⟩ := hks k hk'
    exact ⟨hi, value_lt π hi (latest_lt hi hj hp)⟩

private theorem within_input (π : Fin K → Equiv.Perm (Fin d)) (hk : 1 ≤ K)
    (hv : d ≤ V) (hP : ∀ z, Fits d K (ks z) (P z)) :
    SI.Within d K V (m + 1) (input π ks P) := by
  apply within_readers π hk (by omega) hv
  intro a ha
  obtain ⟨z, rfl⟩ := mem_readers.mp ha
  exact ⟨by dsimp; omega, _, _, rfl, hP z⟩

private theorem within_probe (π : Fin K → Equiv.Perm (Fin d)) (hv : d ≤ V)
    (hP : ∀ z, Fits d K (ks z) (P z)) (hk : k < K) (hq : k < q) (hu : q ≤ d * K) (j : Fin m) :
    SI.Within d K V (m + 1) (input π ks P ++ probe π j k q) := by
  rw [input, List.append_assoc]
  apply within_readers π (by omega) (by omega) hv
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨z, rfl⟩ := mem_readers.mp ha
    exact ⟨by dsimp; omega, _, _, rfl, hP z⟩
  · obtain rfl := List.mem_singleton.mp ha
    exact ⟨by dsimp; omega, _, _, rfl, hu, by simp [hk, hq]⟩

/-- The history with all the readers and one probe. -/
private abbrev hist (π : Fin K → Equiv.Perm (Fin d)) (ks : Fin m → List ℕ) (P : Fin m → ℕ)
    (j : Fin m) (k q : ℕ) := ofTrace (input π ks P ++ probe π j k q)

variable {t : TxnId} {x : ℕ}

private theorem cases_hist (hk : 1 ≤ K) (ht : t ∈ hist π ks P j k q) :
    let T := (hist π ks P j k q).txn t
    (∃ i < K, ∃ v < d, t = ⟨0, i + K * v⟩ ∧ T = write π i v) ∨
    (∃ z : Fin m, t = ⟨1 + z.val, 0⟩ ∧ T = read π (ks z) (P z)) ∨
    (t = ⟨1 + j.val, 1⟩ ∧ T = read π [k] q) := by
  unfold hist input probe at ht ⊢
  rcases cases_readers sid_lt ht with ⟨ht, he⟩ | h
  · obtain ⟨p, hp, rfl⟩ := (mem_iff_of_session_zero sid).mp ht
    have hp' : p < d * K := by simpa [chain] using hp
    refine Or.inl ⟨_, Nat.mod_lt p hk, _, round_lt hk hp', by rw [Nat.mod_add_div], ?_⟩
    rw [he, txn_of_session_zero sid hp]
    simp [chain]
  · exact Or.inr h

private theorem cases_write (hk : 1 ≤ K) (hw : (hist π ks P j k q).toAbs.Writes t x) :
    x < K ∧ ∃ u < d, t = ⟨0, x + K * u⟩ := by
  have ht := mem_of_toAbs_writes hw
  rw [toAbs_writes_iff] at hw
  rcases cases_hist hk ht with ⟨i, hi, u, hu, rfl, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩
  · rw [he] at hw
    obtain rfl := write_key hw
    exact ⟨hi, u, hu, rfl⟩
  · rw [Txn.Writes, he, (read_spec _ _ _).1] at hw
    contradiction
  · rw [Txn.Writes, he, (read_spec _ _ _).1] at hw
    contradiction

private theorem writer_chain {H : History ℕ ℕ} (hd : H.Differentiated)
    (hl : ofTrace (chain π (d * K)) ≤ H) (hx : x < K) (hv : v < d) :
    H.writer? x (value π x v) = some ⟨0, x + K * v⟩ := by
  have hp : x + K * v < (chain π (d * K)).length := by
    simpa [chain] using position_lt hx hv
  have hm := (mem_iff_of_session_zero sid).mpr ⟨_, hp, rfl⟩
  refine (writer?_eq_some_iff hd).mpr ⟨mem_of_le hl hm, ?_⟩
  rw [txn_of_le hl hm, txn_of_session_zero sid hp]
  simpa [chain, (coords hx v).1, (coords hx v).2] using last_write π x v

private theorem writer_eq (hd : (hist π ks P j k q).Differentiated)
    (hx : x < K) (hv : v < d) :
    (hist π ks P j k q).writer? x (value π x v) = some ⟨0, x + K * v⟩ :=
  writer_chain hd
    (ofTrace_le_of_prefix ((List.prefix_append _ _).trans (List.prefix_append _ _))) hx hv

private theorem not_cc (hP : ∀ z, Fits d K (ks z) (P z)) (hm : k ∈ ks j)
    (hq : k < q) (hu : q ≤ d * K) (hlt : latest K q k < latest K (P j) k) :
    ¬ hist π ks P j k q ⊨ .cc := by
  obtain ⟨hk, hp⟩ := (hP j).2 k hm
  have hd := (within_probe π le_rfl hP hk hq hu j).1.1.1.1
  have hs : (hist π ks P j k q).session (1 + j.val) =
      [read π (ks j) (P j), read π [k] q] :=
    session_probe sid_lt (fun z => read π (ks z) (P z)) j _
  let a : TxnId := ⟨0, k + K * latest K (P j) k⟩
  let b : TxnId := ⟨0, k + K * latest K q k⟩
  have h₀ : (hist π ks P j k q).toAbs.wrK k a ⟨1 + j.val, 0⟩ := by
    refine mem_toAbs_reads.mpr ⟨_, ?_, writer_eq hd hk (latest_lt hk hp (hP j).1)⟩
    rw [txn, hs]
    change _ ∈ (read π (ks j) (P j)).extReads
    rw [(read_spec _ _ _).2.2]
    exact List.mem_map.mpr ⟨_, hm, rfl⟩
  have h₁ : (hist π ks P j k q).toAbs.wrK k b ⟨1 + j.val, 1⟩ := by
    exact mem_toAbs_reads.mpr ⟨_, by rw [txn, hs]; exact List.mem_cons_self,
      writer_eq hd hk (latest_lt hk hq hu)⟩
  have path : Relation.TransGen (hist π ks P j k q).toAbs.rel a ⟨1 + j.val, 1⟩ :=
    .tail (.single (Or.inr h₀.wr)) (Or.inl ⟨rfl, Nat.zero_lt_one, mem_of_mem_reads h₁⟩)
  have hab : b.idx < a.idx :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hlt (Nat.zero_lt_of_lt hk)) _
  obtain ⟨p, he⟩ := List.getElem?_of_mem h₁
  rintro ⟨co, hc⟩
  have := hc.strictTotal
  have hne : a ≠ b := fun e => hab.ne' (congrArg TxnId.idx e)
  have hback := hc.ax _ p k _ _ he hne (toAbs_writes_of_wrK h₀) path
  have hf : co b a := hc.rel_le _ _ (Or.inl ⟨rfl, hab, writer_mem_of_mem_reads h₀⟩)
  exact Std.Irrefl.irrefl (r := co) _ (IsTrans.trans _ _ _ hf hback)

/-- Place the reader after `p` writes and its probe after `max p q` writes. -/
private def rank (P : Fin m → ℕ) (q : ℕ) : ℕ → ℕ → ℕ
  | 0, p => 3 * p + 2
  | z + 1, r =>
    if h : z < m then 3 * (if r = 0 then P ⟨z, h⟩ else max (P ⟨z, h⟩) q) + r else r

private theorem rank_mono (s : ℕ) : StrictMono (rank P q s) := by
  intro a b hab
  cases s with
  | zero => simp only [rank]; omega
  | succ s => simp only [rank]; split_ifs <;> omega

private theorem snapshot_rank {ks : List ℕ} {p r : ℕ} (hf : Fits d K ks p) (hr : r ≤ 1)
    (hx : (x, v) ∈ (read π ks p).extReads) :
    x < K ∧ ∃ u < d, v = value π x u ∧
      3 * (x + K * u) + 2 < 3 * p + r ∧ 3 * p + r < 3 * (x + K * (u + 1)) + 2 := by
  rw [(read_spec _ _ _).2.2] at hx
  obtain ⟨i, hi, he⟩ := List.mem_map.mp hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  obtain ⟨hk, hp⟩ := hf.2 i hi
  have := before hk hp
  have hnext : ¬ i + K * (latest K p i + 1) < p := fun h =>
    Nat.not_succ_le_self _ ((latest_iff hk hp).mpr h)
  exact ⟨hk, _, latest_lt hk hp hf.1, rfl, by omega, by omega⟩

private theorem read_rank (hP : ∀ z, Fits d K (ks z) (P z)) (hk : k < K) (hq : k < q)
    (hu : q ≤ d * K) (hle : P j ≤ q) (ht : t ∈ hist π ks P j k q)
    (hr : (x, v) ∈ ((hist π ks P j k q).txn t).extReads) :
    x < K ∧ ∃ u < d, v = value π x u ∧
      3 * (x + K * u) + 2 < rank P q t.sid t.idx ∧
      (t = ⟨0, x + K * (u + 1)⟩ ∨ rank P q t.sid t.idx < 3 * (x + K * (u + 1)) + 2) := by
  rcases cases_hist (by omega) ht with ⟨i, hi, a, ha, rfl, he⟩ | ⟨z, rfl, he⟩ | ⟨rfl, he⟩
  · rw [he] at hr
    cases a with
    | zero => exact absurd hr List.not_mem_nil
    | succ a =>
      obtain ⟨rfl, rfl⟩ : x = i ∧ v = value π i a := Prod.mk.inj (List.mem_singleton.mp hr)
      refine ⟨hi, a, by omega, rfl, ?_, Or.inl rfl⟩
      simp only [rank, Nat.mul_succ]
      omega
  · rw [he] at hr
    obtain ⟨hx, u, hu', hv, h₀, h₁⟩ := snapshot_rank (hP z) (Nat.zero_le 1) hr
    have he' : rank P q (1 + z.val) 0 = 3 * P z := by
      rw [Nat.add_comm 1]
      simp [rank]
    rw [he']
    exact ⟨hx, u, hu', hv, h₀, Or.inr h₁⟩
  · rw [he] at hr
    have hf : Fits d K [k] q := ⟨hu, by simp [hk, hq]⟩
    obtain ⟨hx, u, hu', hv, h₀, h₁⟩ := snapshot_rank hf le_rfl hr
    have he' : rank P q (1 + j.val) 1 = 3 * q + 1 := by
      rw [Nat.add_comm 1]
      simp [rank, max_eq_right hle]
    rw [he']
    exact ⟨hx, u, hu', hv, h₀, Or.inr h₁⟩

private theorem ser (π : Fin K → Equiv.Perm (Fin d)) (hP : ∀ z, Fits d K (ks z) (P z))
    (hk : k < K) (hq : k < q) (hu : q ≤ d * K) (hle : P j ≤ q) :
    hist π ks P j k q ⊨ .ser := by
  let H := hist π ks P j k q
  let r (a b : TxnId) := rank P q a.sid a.idx < rank P q b.sid b.idx
  have : IsStrictOrder TxnId r :=
    { irrefl := fun _ => Nat.lt_irrefl _
      trans := fun _ _ _ => Nat.lt_trans }
  obtain ⟨co, hco, hc⟩ := Acyclic.exists_strictTotalOrder
    (acyclic_of_le_strictOrder (r := r) le_rfl)
  have hd := (within_probe π le_rfl hP hk hq hu j).1.1.1.1
  have hread : ∀ x w t, H.toAbs.wrK x w t →
      r w t ∧ ∀ a, H.toAbs.Writes a x → a ≠ w → a ≠ t → r a w ∨ r t a := by
    intro x w t h
    obtain ⟨v, hv, he⟩ := mem_toAbs_reads.mp h
    obtain ⟨hx, u, hu', rfl, hlo, hhi⟩ := read_rank hP hk hq hu hle (mem_of_mem_reads h) hv
    obtain rfl := Option.some.inj (he.symm.trans (writer_eq hd hx hu'))
    refine ⟨hlo, ?_⟩
    intro a ha hne hat
    obtain ⟨-, y, _, rfl⟩ := cases_write (by omega) ha
    rcases Nat.lt_trichotomy y u with h | rfl | h
    · have := Nat.mul_lt_mul_of_pos_left h (Nat.zero_lt_of_lt hx)
      left
      simp only [r, rank]
      omega
    · exact absurd rfl hne
    · right
      change rank P q t.sid t.idx < 3 * (x + K * y) + 2
      rcases hhi with rfl | hh
      · have hn : y ≠ u + 1 := fun e => hat (by rw [e])
        have := Nat.mul_lt_mul_of_pos_left (show u + 1 < y by omega) (Nat.zero_lt_of_lt hx)
        simp only [rank]
        omega
      · have := Nat.mul_le_mul_left K (show u + 1 ≤ y from h)
        omega
  refine ⟨co, hco, ?_, ?_⟩
  · rintro a b (h | h)
    · apply hc
      change rank P q a.sid a.idx < rank P q b.sid b.idx
      rw [h.1]
      exact rank_mono _ h.2.1
    · obtain ⟨x, hx⟩ := AbsHistory.wr_iff.mp h
      exact hc _ _ (hread x a b hx).1
  · intro t p x w a he hne ha hp
    have ht : a ≠ t := by
      rintro rfl
      exact Std.Irrefl.irrefl (r := co) _ hp
    rcases (hread x w t (List.mem_of_getElem? he)).2 a ha hne ht with h | h
    · exact hc _ _ h
    · exact absurd (IsTrans.trans _ _ _ (hc _ _ h) hp) (Std.Irrefl.irrefl (r := co) t)

/-! ### Independent choices of snapshots -/

/-- For `1 ≤ d`, each key has an initial version. Each later write adds a snapshot. -/
def snapshots (π : Fin K → Equiv.Perm (Fin d)) (g : Fin m → Fin (K * (d - 1) + 1)) :
    List (Arrival ℕ ℕ) :=
  input π (fun _ => List.range K) (fun z => K + (g z).val)

private theorem fits_range (hd : 1 ≤ d) (p : Fin (K * (d - 1) + 1)) :
    Fits d K (List.range K) (K + p.val) := by
  have he : d * K = K + K * (d - 1) := by
    rw [Nat.mul_comm d K, Nat.add_comm K, ← Nat.mul_succ, show (d - 1).succ = d by omega]
  refine ⟨by omega, ?_⟩
  intro k hk
  exact ⟨List.mem_range.mp hk, (List.mem_range.mp hk).trans_le (Nat.le_add_right _ _)⟩

/-- The snapshots fit in one writer session and `m` reader sessions. -/
theorem within_snapshots (hk : 1 ≤ K) (hd : 1 ≤ d) (hv : d ≤ V)
    (g : Fin m → Fin (K * (d - 1) + 1)) :
    SI.Within d K V (m + 1) (snapshots π g) :=
  within_input _ hk hv (fun z => fits_range hd (g z))

/-- For CC through SER, the probe accepts the earlier choice and rejects the later choice
in session `1 + j`. Both traces meet the same limits. -/
theorem separates (π : Fin K → Equiv.Perm (Fin d)) {g f : Fin m → Fin (K * (d - 1) + 1)}
    (hi : Level.cc ≤ I) (hk : 1 ≤ K) (hd : 1 ≤ d) (h : (g j).val < (f j).val) :
    ∃ w, SI.Within d K d (m + 1) (snapshots π g ++ w) ∧
      SI.Within d K d (m + 1) (snapshots π f ++ w) ∧
      ofTrace (snapshots π g ++ w) ⊨ I ∧ ¬ ofTrace (snapshots π f ++ w) ⊨ I := by
  let p := K + (g j).val
  have hx := Nat.mod_lt p hk
  have hp : p % K < p := hx.trans_le (Nat.le_add_right _ _)
  have hp' : p < K + (f j).val := Nat.add_lt_add_left h _
  have hu : p ≤ d * K := (fits_range hd (g j)).1
  have hlt : latest K p (p % K) < latest K (K + (f j).val) (p % K) := by
    have he := Nat.mod_add_div p K
    have hl : ¬ p / K ≤ latest K p (p % K) := by
      rw [latest_iff hx hp, he]
      exact Nat.lt_irrefl _
    exact (Nat.lt_of_not_ge hl).trans_le ((latest_iff hx (hp.trans hp')).mpr (he.trans_lt hp'))
  let P := fun z => K + (g z).val
  let Q := fun z => K + (f z).val
  have hg : ∀ z, Fits d K (List.range K) (P z) := fun z => fits_range hd (g z)
  have hf : ∀ z, Fits d K (List.range K) (Q z) := fun z => fits_range hd (f z)
  exact ⟨probe π j (p % K) p, within_probe π le_rfl hg hx hp hu j,
    within_probe π le_rfl hf hx hp hu j, (ser π hg hx hp hu (j := j) le_rfl).mono (Level.le_ser I),
    fun hs => not_cc hf (List.mem_range.mpr hx) hp hu (j := j) hlt (hs.mono hi)⟩

/-- For CC through SER, a read of the previous value of the first key that changes between
the cuts separates them. -/
theorem distinguishable_snapshots {g f : Fin m → Fin (K * (d - 1) + 1)}
    (hi : Level.cc ≤ I) (hk : 1 ≤ K) (hd : 1 ≤ d) (hne : g ≠ f) :
    Distinguishable I (Admissible.updateStale d) (snapshots π g) (snapshots π f) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with h | h
  · obtain ⟨w, hw, hw', h₀, h₁⟩ := separates π hi hk hd h
    exact ⟨w, hw.1, hw'.1, fun he => h₁ (he.mp h₀)⟩
  · obtain ⟨w, hw, hw', h₀, h₁⟩ := separates π hi hk hd h
    exact ⟨w, hw'.1, hw.1, fun he => h₁ (he.mpr h₀)⟩

/--
Let session 0 write all `d` rounds in order. If one transaction reads a version of each key
from these writers and the history satisfies CC, its row is one of the snapshot choices.
-/
theorem row_eq_snapshot {H : History ℕ ℕ} (hk : 1 ≤ K) (row : Fin K → Fin d)
    (hw : ∀ i : Fin K, ∀ v < d, H.toAbs.Writes ⟨0, i.val + K * v⟩ i.val)
    (hr : ∀ i : Fin K, H.toAbs.wrK i.val ⟨0, i.val + K * (row i).val⟩ t) (hc : H ⊨ .cc) :
    ∃ c : Fin (K * (d - 1) + 1), ∀ i : Fin K, (row i).val = latest K (K + c.val) i.val := by
  let pos (i : Fin K) := i.val + K * (row i).val
  obtain ⟨z, -, hz⟩ := Finset.exists_max_image Finset.univ pos
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have htop (i : Fin K) : pos i ≤ pos z := hz i (Finset.mem_univ _)
  have hmin : K ≤ pos z + 1 := by
    have h := htop ⟨K - 1, by omega⟩
    unfold pos at h ⊢
    dsimp at h
    omega
  have hmax : pos z < d * K := position_lt z.isLt (row z).isLt
  have he : d * K = K + K * (d - 1) := by
    rw [Nat.mul_comm d K, Nat.add_comm K, ← Nat.mul_succ,
      show (d - 1).succ = d from by have := (row z).isLt; omega]
  refine ⟨⟨pos z + 1 - K, by omega⟩, fun i => ?_⟩
  dsimp only
  rw [Nat.add_sub_cancel' hmin]
  have hp : i.val < pos z + 1 := by omega
  refine Nat.le_antisymm ((latest_iff i.isLt hp).mpr (Nat.lt_succ_of_le (htop i))) ?_
  by_contra! h
  have hl := latest_lt i.isLt hp (show pos z + 1 ≤ d * K from hmax)
  let a : TxnId := ⟨0, i.val + K * ((row i).val + 1)⟩
  let b : TxnId := ⟨0, pos i⟩
  let w : TxnId := ⟨0, pos z⟩
  have ha : H.toAbs.Writes a i.val := hw i _ (by omega)
  have hba : b.idx < a.idx := by simp [a, b, pos, Nat.mul_succ]; omega
  have haw : a.idx ≤ w.idx :=
    Nat.le_of_lt_succ ((latest_iff i.isLt hp).mp (Nat.succ_le_of_lt h))
  have path : Relation.TransGen H.toAbs.rel a t := by
    rcases Nat.eq_or_lt_of_le haw with h | h
    · have heq : a = w := by change (⟨0, a.idx⟩ : TxnId) = ⟨0, w.idx⟩; rw [h]
      rw [heq]
      exact .single (Or.inr (hr z).wr)
    · have hso : H.toAbs.so a w := ⟨rfl, h, writer_mem_of_mem_reads (hr z)⟩
      exact .tail (.single (Or.inl hso)) (Or.inr (hr z).wr)
  obtain ⟨co, hc⟩ := hc
  have := hc.strictTotal
  obtain ⟨p, he⟩ := List.getElem?_of_mem (hr i)
  have hne : a ≠ b := fun e => hba.ne' (congrArg TxnId.idx e)
  have hback := hc.ax _ p i.val _ _ he hne ha path
  have hf : co b a := hc.rel_le _ _ (Or.inl ⟨rfl, hba, mem_of_toAbs_writes ha⟩)
  exact Std.Irrefl.irrefl (r := co) _ (IsTrans.trans _ _ _ hf hback)

/-! ### Different orders of the window values -/

/-- The number of writes up to and including the write of `x` to key `i`. -/
private def cut (π : Fin K → Equiv.Perm (Fin d)) (i : Fin K) (x : Fin d) :=
  i.val + K * ((π i).symm x).val + 1

private theorem cut_lt (π : Fin K → Equiv.Perm (Fin d)) (i : Fin K) (x : Fin d) :
    i.val < cut π i x := by unfold cut; omega

private theorem cut_le (π : Fin K → Equiv.Perm (Fin d)) (i : Fin K) (x : Fin d) :
    cut π i x ≤ d * K := position_lt i.isLt ((π i).symm x).isLt

private theorem cut_fits (π : Fin K → Equiv.Perm (Fin d)) (i : Fin K) (x : Fin d) :
    Fits d K [i.val] (cut π i x) :=
  ⟨cut_le π i x, by simp [cut_lt]⟩

private theorem latest_cut (π : Fin K → Equiv.Perm (Fin d)) (i : Fin K) (x : Fin d) :
    latest K (cut π i x) i.val = ((π i).symm x).val := by
  rw [latest, cut, Nat.add_sub_cancel, Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt i.isLt)]

private theorem read_cut (π : Fin K → Equiv.Perm (Fin d)) (i : Fin K) (x : Fin d) :
    read π [i.val] (cut π i x) = ⟨[.read i.val x.val]⟩ := by
  simp [read, latest_cut, value]

/-- Read two values of the same key in a new session, one value per transaction. -/
def orderProbe (m : ℕ) (i : Fin K) (x y : Fin d) : List (Arrival ℕ ℕ) :=
  [⟨1 + m, ⟨[.read i.val x.val]⟩⟩, ⟨1 + m, ⟨[.read i.val y.val]⟩⟩]

/-- The first `m` sessions read all keys. The new session reads only the probe key. -/
private def probeKeys (m : ℕ) (i : Fin K) : Fin (m + 1) → List ℕ :=
  Fin.snoc (fun _ => List.range K) [i.val]

/-- The first probe transaction reads at the cut of its value. -/
private def probeCuts (π : Fin K → Equiv.Perm (Fin d)) (g : Fin m → Fin (K * (d - 1) + 1))
    (i : Fin K) (x : Fin d) : Fin (m + 1) → ℕ :=
  Fin.snoc (fun z => K + (g z).val) (cut π i x)

private theorem orderProbe_eq (π : Fin K → Equiv.Perm (Fin d)) (g : Fin m → Fin (K * (d - 1) + 1))
    (i : Fin K) (x y : Fin d) :
    snapshots π g ++ orderProbe m i x y =
      input π (probeKeys m i) (probeCuts π g i x) ++ probe π (Fin.last m) i.val (cut π i y) := by
  simp only [snapshots, input, readers, ← List.ofFn_eq_map]
  rw [List.ofFn_succ']
  simp [probe, orderProbe, probeKeys, probeCuts, read_cut]

private theorem fits_cuts (π : Fin K → Equiv.Perm (Fin d)) (g : Fin m → Fin (K * (d - 1) + 1))
    (i : Fin K) (x : Fin d) :
    ∀ z, Fits d K (probeKeys m i z) (probeCuts π g i x z) := by
  intro z
  cases z using Fin.lastCases with
  | last => simpa [probeKeys, probeCuts] using cut_fits π i x
  | cast z =>
    simpa [probeKeys, probeCuts] using fits_range (Nat.zero_lt_of_lt x.isLt) (g z)

/-- A new session suffices for an order probe after all the snapshots. -/
theorem within_orderProbe (π : Fin K → Equiv.Perm (Fin d)) (g : Fin m → Fin (K * (d - 1) + 1))
    (i : Fin K) (x y : Fin d) :
    SI.Within d K d (m + 2) (snapshots π g ++ orderProbe m i x y) := by
  rw [orderProbe_eq]
  exact within_probe π le_rfl (fits_cuts π g i x) i.isLt
    (cut_lt π i y) (cut_le π i y) (Fin.last m)

/-- For CC through SER the order probe succeeds exactly when it reads in writer order. -/
theorem sat_orderProbe_iff (hi : Level.cc ≤ I) (π : Fin K → Equiv.Perm (Fin d))
    (g : Fin m → Fin (K * (d - 1) + 1)) (i : Fin K) (x y : Fin d) :
    ofTrace (snapshots π g ++ orderProbe m i x y) ⊨ I ↔
      (π i).symm x ≤ (π i).symm y := by
  rw [orderProbe_eq]
  have hf := fits_cuts π g i x
  have he : probeCuts π g i x (Fin.last m) = cut π i x := by simp [probeCuts]
  constructor
  · intro h
    by_contra! hn
    have hlt : latest K (cut π i y) i.val <
        latest K (probeCuts π g i x (Fin.last m)) i.val := by
      rw [he, latest_cut, latest_cut]
      exact hn
    exact not_cc hf (by simp [probeKeys]) (cut_lt π i y) (cut_le π i y)
      (j := Fin.last m) hlt (h.mono hi)
  · intro h
    have hle : cut π i x ≤ cut π i y :=
      Nat.succ_le_succ (Nat.add_le_add_left (Nat.mul_le_mul_left K h) _)
    exact (ser π hf i.isLt (cut_lt π i y) (cut_le π i y) (j := Fin.last m)
      (he.trans_le hle)).mono (Level.le_ser I)

/-- Every combination of window orders and snapshots satisfies all levels. -/
theorem sat_snapshots (I : Level) (hk : 1 ≤ K) (hd : 1 ≤ d)
    (π : Fin K → Equiv.Perm (Fin d)) (g : Fin m → Fin (K * (d - 1) + 1)) :
    ofTrace (snapshots π g) ⊨ I := by
  let i : Fin K := ⟨0, hk⟩
  let x : Fin d := ⟨0, hd⟩
  have hs := (sat_orderProbe_iff (Level.le_ser .cc) π g i x x).mpr le_rfl
  exact (hs.of_le (ofTrace_le_of_prefix (List.prefix_append _ _))
    (within_orderProbe π g i x x).1.1.1.1).mono (Level.le_ser I)

/-- For CC through SER, different window orders are distinguishable on `updateStale d`. -/
theorem distinguishable_windows {σ : Fin K → Equiv.Perm (Fin d)}
    (hi : Level.cc ≤ I) (hne : π ≠ σ) (g f : Fin m → Fin (K * (d - 1) + 1)) :
    Distinguishable I (Admissible.updateStale d) (snapshots π g) (snapshots σ f) := by
  obtain ⟨i, hi'⟩ := Function.ne_iff.mp hne
  obtain ⟨x, y, h, h'⟩ := OneKey.exists_ltOf_of_ne hi'
  rw [OneKey.ltOf_order] at h h'
  refine ⟨orderProbe m i x y, (within_orderProbe π g i x y).1,
    (within_orderProbe σ f i x y).1, ?_⟩
  rw [sat_orderProbe_iff hi, sat_orderProbe_iff hi]
  intro he
  apply h'
  exact lt_of_le_of_ne (he.mp h.le) ((σ i).symm.injective.ne
    (fun e => h.ne (congrArg (π i).symm e)))

/-- The permutations need one writer session, `K` keys and `d` available values. -/
theorem within_chain (π : Fin K → Equiv.Perm (Fin d)) (hk : 1 ≤ K)
    (hs : 1 ≤ S) (hv : d ≤ V) : SI.Within d K V S (chain π (d * K)) :=
  within (noBlind π hk le_rfl) (names π hk hs) hv

/-! ### The limit on arbitrary matrices of reads with a fixed writer order -/

/-- One transaction reads key `i` from round `r i` for each key. -/
def rowTxn (π : Fin K → Equiv.Perm (Fin d)) (r : Fin K → Fin d) : Txn ℕ ℕ :=
  ⟨(List.finRange K).map fun i => .read i.val (value π i.val (r i).val)⟩

/-- Each row gives one session's round choices. The choices need not form a snapshot. -/
def matrix (π : Fin K → Equiv.Perm (Fin d)) (R : Fin m → Fin K → Fin d) :
    List (Arrival ℕ ℕ) :=
  chain π (d * K) ++ readers 1 (fun z => rowTxn π (R z))

variable {R : Fin m → Fin K → Fin d}

private theorem row_spec (π : Fin K → Equiv.Perm (Fin d)) (r : Fin K → Fin d) :
    (rowTxn π r).writeKeys = [] ∧ (rowTxn π r).IntConsistent ∧
      (rowTxn π r).extReads =
        (List.finRange K).map fun i => (i.val, value π i.val (r i).val) :=
  reads_spec _ Fin.val (fun i => value π i.val (r i).val)

/-- All round choices meet the input limits, including those that violate CC. -/
theorem within_matrix (hk : 1 ≤ K) (hv : d ≤ V) (π : Fin K → Equiv.Perm (Fin d))
    (R : Fin m → Fin K → Fin d) : SI.Within d K V (m + 1) (matrix π R) := by
  refine within (append_readers (noBlind π hk le_rfl) ?_)
    (namesBelow_append.mpr ⟨names π hk (by omega), ?_⟩) hv
  · intro a ha
    obtain ⟨z, rfl⟩ := mem_readers.mp ha
    obtain ⟨hw, hc, hr⟩ := row_spec π (R z)
    refine ⟨hw, hc, ?_⟩
    rw [hr]
    intro kv hkv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hkv
    exact writer_mem π i.isLt (position_lt i.isLt (R z i).isLt)
  · intro a ha
    obtain ⟨z, rfl⟩ := mem_readers.mp ha
    refine ⟨by dsimp; omega, ?_⟩
    intro o ho
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ho
    exact ⟨i.isLt, value_lt π i.isLt (R z i).isLt⟩

private theorem matrix_eq {g : Fin m → Fin (K * (d - 1) + 1)}
    (h : ∀ z i, (R z i).val = latest K (K + (g z).val) i.val) :
    matrix π R = snapshots π g := by
  have he : (List.finRange K).map Fin.val = List.range K := by
    apply List.ext_getElem <;> simp
  have he' (z : Fin m) : rowTxn π (R z) = read π (List.range K) (K + (g z).val) := by
    simp only [rowTxn, read, ← he, List.map_map, Function.comp_def, h]
  simp only [matrix, snapshots, input, he']

/-- From CC through SER, a matrix succeeds exactly when every row is a snapshot. -/
theorem sat_matrix_iff (hi : Level.cc ≤ I) (hk : 1 ≤ K) (hd : 1 ≤ d)
    (π : Fin K → Equiv.Perm (Fin d)) (R : Fin m → Fin K → Fin d) :
    ofTrace (matrix π R) ⊨ I ↔ ∃ g : Fin m → Fin (K * (d - 1) + 1),
      ∀ z i, (R z i).val = latest K (K + (g z).val) i.val := by
  constructor
  · intro hs
    have hw := (within_matrix hk le_rfl π R).1.1.1.1
    have hl : ofTrace (chain π (d * K)) ≤ ofTrace (matrix π R) :=
      ofTrace_le_of_prefix (List.prefix_append _ _)
    refine Classical.axiomOfChoice
      (r := fun z (c : Fin (K * (d - 1) + 1)) =>
        ∀ i, (R z i).val = latest K (K + c.val) i.val) ?_
    intro z
    refine row_eq_snapshot (t := ⟨1 + z.val, 0⟩) hk (R z) ?_ ?_ (hs.mono hi)
    · intro i v hv
      exact Txn.writes_of_lastWrite (lastWrite_of_writer? (writer_chain hw hl i.isLt hv))
    · intro i
      refine mem_toAbs_reads.mpr ⟨_, ?_, writer_chain hw hl i.isLt (R z i).isLt⟩
      rw [txn, matrix, session_append_readers sid_lt]
      change _ ∈ (rowTxn π (R z)).extReads
      rw [(row_spec π (R z)).2.2]
      exact List.mem_map.mpr ⟨i, by simp, rfl⟩
  · rintro ⟨g, h⟩
    rw [matrix_eq h]
    exact sat_snapshots I hk hd π g

private theorem matrix_code (hi : Level.cc ≤ I) (hk : 1 ≤ K) (hd : 1 ≤ d)
    (π : Fin K → Equiv.Perm (Fin d)) (R : Fin m → Fin K → Fin d) :
    ∃ c : Option (Fin m → Fin (K * (d - 1) + 1)),
      match c with
      | none => ¬ ofTrace (matrix π R) ⊨ I
      | some g => matrix π R = snapshots π g := by
  by_cases h : ofTrace (matrix π R) ⊨ I
  · obtain ⟨g, hg⟩ := (sat_matrix_iff hi hk hd π R).mp h
    exact ⟨some g, matrix_eq hg⟩
  · exact ⟨none, h⟩

/--
For CC through SER, fix the orders with `1 ≤ K` and `1 ≤ d`.
A pairwise distinguishable family on `updateStale d` has at most one failure
and one matrix per snapshot vector.
-/
theorem card_le_snapshots_add_one {ι : Type} [Fintype ι] (hi : Level.cc ≤ I)
    (hk : 1 ≤ K) (hd : 1 ≤ d) (π : Fin K → Equiv.Perm (Fin d))
    (F : ι → Fin m → Fin K → Fin d)
    (h : ∀ a b, a ≠ b →
      Distinguishable I (Admissible.updateStale d) (matrix π (F a)) (matrix π (F b))) :
    Fintype.card ι ≤ (K * (d - 1) + 1) ^ m + 1 := by
  choose c hc using fun a => matrix_code hi hk hd π (F a)
  have hinj : Function.Injective c := by
    intro a b he
    by_contra hn
    have ha := hc a
    have hb := hc b
    rw [he] at ha
    cases e : c b with
    | none =>
      rw [e] at ha hb
      exact not_distinguishable_of_not_sat (fun _ hw => hw.1.1.1) ha hb (h a b hn)
    | some g =>
      rw [e] at ha hb
      have h' := h a b hn
      dsimp only at ha hb
      rw [ha, hb] at h'
      exact not_distinguishable_self _ h'
  simpa only [Fintype.card_option, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective c hinj

/--
For CC through SER, fix the orders with `2 ≤ K`, `2 ≤ d` and `1 ≤ m`.
All snapshot vectors and one failure give a maximum pairwise distinguishable
family on `updateStale d`.
-/
theorem exists_matrices (hi : Level.cc ≤ I) (hk : 2 ≤ K) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (π : Fin K → Equiv.Perm (Fin d)) :
    ∃ F : Option (Fin m → Fin (K * (d - 1) + 1)) → Fin m → Fin K → Fin d,
      ∀ a b, a ≠ b →
        Distinguishable I (Admissible.updateStale d) (matrix π (F a)) (matrix π (F b)) := by
  have hk' : 1 ≤ K := by omega
  have hd' : 1 ≤ d := by omega
  let bad : Fin m → Fin K → Fin d := fun _ i => ⟨if i.val = 0 then 0 else 1, by
    split <;> omega⟩
  have hbad : ¬ ofTrace (matrix π bad) ⊨ I := by
    intro h
    obtain ⟨g, hg⟩ := (sat_matrix_iff hi hk' hd' π bad).mp h
    let z : Fin m := ⟨0, hm⟩
    have h₀ := hg z ⟨0, hk'⟩
    have h₁ := hg z ⟨1, hk⟩
    simp [bad] at h₀ h₁
    have hp := (latest_iff hk (by omega : 1 < K + (g z).val)).mp h₁.le
    have := (latest_iff hk' (by omega : 0 < K + (g z).val)).mpr
      (show 0 + K * 1 < K + (g z).val by omega)
    omega
  let good := fun (g : Fin m → Fin (K * (d - 1) + 1)) (z : Fin m) (i : Fin K) =>
    (⟨latest K (K + (g z).val) i.val,
      latest_lt i.isLt (by omega) (fits_range hd' (g z)).1⟩ : Fin d)
  have he (g) : matrix π (good g) = snapshots π g := matrix_eq (fun _ _ => rfl)
  have sep (g) : Distinguishable I (Admissible.updateStale d)
      (matrix π bad) (matrix π (good g)) := by
    rw [he]
    refine ⟨[], ?_⟩
    simp only [List.append_nil]
    exact ⟨(within_matrix hk' le_rfl π bad).1, (within_snapshots hk' hd' le_rfl g).1,
      fun h => hbad (h.mpr (sat_snapshots I hk' hd' π g))⟩
  refine ⟨fun c => c.elim bad good, ?_⟩
  rintro (_ | g) (_ | f) h
  · exact absurd rfl h
  · exact sep f
  · exact distinguishable_symm (sep g)
  · change Distinguishable _ _ (matrix π (good g)) (matrix π (good f))
    rw [he, he]
    exact distinguishable_snapshots hi hk' hd' (fun e => h (congrArg some e))

/-- One permutation per key and one snapshot per reader session. -/
private abbrev Choices (d K m : ℕ) :=
  (Fin K → Equiv.Perm (Fin d)) × (Fin m → Fin (K * (d - 1) + 1))

private theorem distinguishable_choices (hi : Level.cc ≤ I) (hk : 1 ≤ K) (hd : 1 ≤ d)
    (a b : Choices d K m) (hne : a ≠ b) :
    Distinguishable I (Admissible.updateStale d) (snapshots a.1 a.2) (snapshots b.1 b.2) := by
  obtain ⟨π, g⟩ := a
  obtain ⟨σ, f⟩ := b
  by_cases he : π = σ
  · subst σ
    exact distinguishable_snapshots hi hk hd (fun e => hne (Prod.ext rfl e))
  · exact distinguishable_windows hi he g f

end Rounds

/--
For CC through SER, let the checker be correct on `Admissible.updateStale d`.
For `2 ≤ K`, `2 ≤ S` and `2 ≤ d ≤ V`, its states on `SI.Within d K V S` need at least
`(K * (d - 1) + 1) ^ (S - 1) + 1` codes, including one code for a violation.
-/
theorem snapshots_add_one_le_two_pow (hi : Level.cc ≤ I) {C : OnlineChecker ℕ ℕ} {b : ℕ}
    (hk : 2 ≤ K) (hs : 2 ≤ S) (hd : 2 ≤ d) (hv : d ≤ V)
    (hc : C.Monitors I (Admissible.updateStale d)) (hb : C.UsesBits (SI.Within d K V S) b) :
    (K * (d - 1) + 1) ^ (S - 1) + 1 ≤ 2 ^ b := by
  cases S with
  | zero => omega
  | succ m =>
    let π := fun _ : Fin K => Equiv.refl (Fin d)
    obtain ⟨F, hF⟩ := Rounds.exists_matrices (m := m) hi hk hd (by omega) π
    have h := hc.card_le_two_pow_of_distinguishable (fun i => Rounds.matrix π (F i))
      (fun i => Rounds.within_matrix (by omega) hv π (F i)) hF hb
    simpa only [Fintype.card_option, Fintype.card_fun, Fintype.card_fin, Nat.add_sub_cancel] using h

/--
For CC through SER, let the checker be correct on `Admissible.updateStale d`.
If `1 ≤ K`, `1 ≤ S` and `1 ≤ d ≤ V`, its states on `SI.Within d K V S` require one code
per combination of window orders and snapshots. An order probe can use a new session.
-/
theorem windows_snapshots_le_two_pow (hi : Level.cc ≤ I) {C : OnlineChecker ℕ ℕ} {b : ℕ}
    (hk : 1 ≤ K) (hs : 1 ≤ S) (hd : 1 ≤ d) (hv : d ≤ V)
    (hc : C.Monitors I (Admissible.updateStale d)) (hb : C.UsesBits (SI.Within d K V S) b) :
    (Nat.factorial d) ^ K * (K * (d - 1) + 1) ^ (S - 1) ≤ 2 ^ b := by
  cases S with
  | zero => omega
  | succ m =>
    have h := hc.card_le_two_pow_of_distinguishable
      (fun p : Rounds.Choices d K m => Rounds.snapshots p.1 p.2)
      (fun p => Rounds.within_snapshots hk hd hv p.2)
      (Rounds.distinguishable_choices hi hk hd) hb
    simpa only [Rounds.Choices, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_perm, Nat.add_sub_cancel] using h

/--
For CC through SER, let the checker be correct on `Admissible.updateStale d`.
If `1 ≤ K`, `1 ≤ S` and `1 ≤ d ≤ V`, the ceiling of the binary logarithm of the combined
count is a lower bound in bits on `SI.Within d K V S`.
-/
theorem needsBits_windows_snapshots (hi : Level.cc ≤ I) (hk : 1 ≤ K) (hs : 1 ≤ S)
    (hd : 1 ≤ d) (hv : d ≤ V) :
    NeedsBits I (Admissible.updateStale d) (SI.Within d K V S)
      (Nat.clog 2 ((Nat.factorial d) ^ K * (K * (d - 1) + 1) ^ (S - 1))) :=
  fun _ hc _ hb => Nat.clog_le_of_le_pow (windows_snapshots_le_two_pow hi hk hs hd hv hc hb)

/-- Session 0 reads version 0 of key 0 after it writes version 1. -/
private def failure : List (Arrival ℕ ℕ) := pair 0 ++ [⟨0, Sessions.read 0⟩]

private theorem failure_not_cc : ¬ ofTrace failure ⊨ .cc := by
  rw [← Reference.saturation_decides le_rfl (ofTrace failure) trivial]
  decide +kernel

/--
For CC through SER, let the checker be correct on `Admissible.updateStale d`.
For `1 ≤ K`, `1 ≤ S` and `2 ≤ d ≤ V`, its states on `SI.Within d K V S` need one code
per combination of window orders and snapshots and one more for a violation.
An order probe can use a new session.
-/
theorem windows_snapshots_add_one_le_two_pow (hi : Level.cc ≤ I)
    {C : OnlineChecker ℕ ℕ} {b : ℕ} (hk : 1 ≤ K) (hs : 1 ≤ S) (hd : 2 ≤ d) (hv : d ≤ V)
    (hc : C.Monitors I (Admissible.updateStale d)) (hb : C.UsesBits (SI.Within d K V S) b) :
    (Nat.factorial d) ^ K * (K * (d - 1) + 1) ^ (S - 1) + 1 ≤ 2 ^ b := by
  have hbad : SI.Within d K V S failure := by
    have h : SI.Within 2 1 2 1 failure := by decide +kernel
    exact ⟨⟨h.1.1, h.1.2.mono hd⟩, h.2.mono hs hk (hd.trans hv)⟩
  obtain _ | m := S
  · omega
  have hd' : 1 ≤ d := by omega
  let F (p : Rounds.Choices d K m) := Rounds.snapshots p.1 p.2
  have ok (p) : SI.Within d K V (m + 1) (F p) := Rounds.within_snapshots hk hd' hv p.2
  have sep (p) : Distinguishable I (Admissible.updateStale d) failure (F p) := by
    refine ⟨[], ?_⟩
    simp only [List.append_nil]
    exact ⟨hbad.1, (ok p).1, fun e =>
      failure_not_cc ((e.mpr (Rounds.sat_snapshots I hk hd' p.1 p.2)).mono hi)⟩
  let G (x : Option (Rounds.Choices d K m)) := x.elim failure F
  have hmem : ∀ x, SI.Within d K V (m + 1) (G x)
    | none => hbad
    | some p => ok p
  have hsep : ∀ x y, x ≠ y → Distinguishable I (Admissible.updateStale d) (G x) (G y) := by
    rintro (_ | a) (_ | b) h
    · exact absurd rfl h
    · exact sep b
    · exact distinguishable_symm (sep a)
    · exact Rounds.distinguishable_choices hi hk hd' a b (fun e => h (congrArg some e))
  simpa only [Rounds.Choices, Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_perm, Nat.add_sub_cancel] using
    hc.card_le_two_pow_of_distinguishable G hmem hsep hb

/--
For CC through SER, let the checker be correct on `Admissible.updateStale d`.
For `1 ≤ K`, `1 ≤ S` and `2 ≤ d ≤ V`, the ceiling of the binary logarithm of the combined
count with one failure is a lower bound in bits on `SI.Within d K V S`.
-/
theorem needsBits_windows_snapshots_add_one (hi : Level.cc ≤ I) (hk : 1 ≤ K) (hs : 1 ≤ S)
    (hd : 2 ≤ d) (hv : d ≤ V) :
    NeedsBits I (Admissible.updateStale d) (SI.Within d K V S)
      (Nat.clog 2 ((Nat.factorial d) ^ K * (K * (d - 1) + 1) ^ (S - 1) + 1)) :=
  fun _ hc _ hb =>
    Nat.clog_le_of_le_pow (windows_snapshots_add_one_le_two_pow hi hk hs hd hv hc hb)

/--
For CC through SER, let the checker be correct on `Admissible.updateStale d`.
For `1 ≤ K` and `1 ≤ d ≤ V`, its states on `SI.Within d K V S` need at least
`(K * (d - 1) + 1) ^ (S - 1)` different codes.
-/
theorem snapshots_le_two_pow (hi : Level.cc ≤ I) {C : OnlineChecker ℕ ℕ} {b : ℕ}
    (hk : 1 ≤ K) (hd : 1 ≤ d) (hv : d ≤ V) (hc : C.Monitors I (Admissible.updateStale d))
    (hb : C.UsesBits (SI.Within d K V S) b) : (K * (d - 1) + 1) ^ (S - 1) ≤ 2 ^ b := by
  cases S with
  | zero =>
    rw [show 0 - 1 = 0 by rfl, Nat.pow_zero]
    exact Nat.two_pow_pos b
  | succ m =>
    let π := fun _ : Fin K => Equiv.refl (Fin d)
    have h := hc.card_le_two_pow_of_distinguishable (Rounds.snapshots (m := m) π)
      (Rounds.within_snapshots hk hd hv)
      (fun _ _ h => Rounds.distinguishable_snapshots hi hk hd h) hb
    simpa only [Fintype.card_fun, Fintype.card_fin, Nat.add_sub_cancel] using h

/--
For CC through SER, let the checker be correct on `Admissible.updateStale d`.
For `1 ≤ K` and `1 ≤ d ≤ V`, the ceiling of the binary logarithm of the snapshot count
is a lower bound in bits on `SI.Within d K V S`.
-/
theorem needsBits_snapshots (hi : Level.cc ≤ I) (hk : 1 ≤ K) (hd : 1 ≤ d) (hv : d ≤ V) :
    NeedsBits I (Admissible.updateStale d) (SI.Within d K V S)
      (Nat.clog 2 ((K * (d - 1) + 1) ^ (S - 1))) :=
  fun _ hc _ hb => Nat.clog_le_of_le_pow (snapshots_le_two_pow hi hk hd hv hc hb)

/--
For CC through SER, let the checker be correct on `Admissible.updateStale d`.
If `1 ≤ K`, `1 ≤ S` and `d ≤ V`, its states on `SI.Within d K V S` need at least
`(Nat.factorial d) ^ K` codes. The prefixes use session 0. The probes use session 1.
-/
theorem windows_le_two_pow (hi : Level.cc ≤ I) {C : OnlineChecker ℕ ℕ} {b : ℕ}
    (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : d ≤ V) (hc : C.Monitors I (Admissible.updateStale d))
    (hb : C.UsesBits (SI.Within d K V S) b) : (Nat.factorial d) ^ K ≤ 2 ^ b := by
  have h := hc.card_le_two_pow_of_distinguishable
    (fun π : Fin K → Equiv.Perm (Fin d) => Rounds.chain π (d * K))
    (fun π => Rounds.within_chain π hk hs hv)
    (fun _ _ h => by
      simpa [Rounds.snapshots, Rounds.input, readers] using
        Rounds.distinguishable_windows hi h (m := 0) Fin.elim0 Fin.elim0) hb
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_perm] using h

/--
For CC through SER, let the checker be correct on `Admissible.updateStale d`.
If `1 ≤ K`, `1 ≤ S` and `d ≤ V`, its states on `SI.Within d K V S` require at least
`K * Nat.log 2 (Nat.factorial d)` bits.
-/
theorem needsBits_windows (hi : Level.cc ≤ I) (hk : 1 ≤ K) (hs : 1 ≤ S) (hv : d ≤ V) :
    NeedsBits I (Admissible.updateStale d) (SI.Within d K V S)
      (K * Nat.log 2 (Nat.factorial d)) := by
  intro C hc b hb
  refine (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    (le_trans ?_ (windows_le_two_pow hi hk hs hv hc hb))
  rw [Nat.mul_comm, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.factorial_ne_zero d)) _

/-! ### A range with the full power of the staleness limit -/

/-- Pair factor `m + 1` with factor `d - m`. Their product is at least `d`. -/
private theorem pairs (d m : ℕ) (hm : 2 * m ≤ d) :
    d ^ m * Nat.factorial (d - m) ≤ Nat.factorial m * Nat.factorial d := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : d ≤ (m + 1) * (d - m) := by
      have := Nat.mul_le_mul_left m (show 1 ≤ d - m by omega)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [Nat.pow_succ, Nat.factorial_succ, Nat.mul_assoc (m + 1)]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)).trans ?_
    have he : Nat.factorial (d - m) = (d - m) * Nat.factorial (d - (m + 1)) := by
      rw [← Nat.sub_sub, Nat.mul_factorial_pred (by omega)]
    have h' := Nat.mul_le_mul_left (m + 1) (ih (by omega))
    rw [he] at h'
    exact le_trans (le_of_eq (by ring)) h'

private theorem pow_half (d : ℕ) : d ^ (d / 2) ≤ Nat.factorial d := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos (d / 2))
  rw [Nat.mul_comm (Nat.factorial d)]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))) (pairs d _ (by omega))

/--
For CC through SER, let the checker be correct on `Admissible.updateStale d`.
For `d ≤ V` and `(K - 1) * (S - 1) ≤ K * (d / 2)`, its states on `SI.Within d K V S`
need at least `d ^ (K * (S - 1))` codes.
-/
theorem pow_le_two_pow_keys (hi : Level.cc ≤ I) {C : OnlineChecker ℕ ℕ} {b : ℕ}
    (hv : d ≤ V) (h : (K - 1) * (S - 1) ≤ K * (d / 2))
    (hc : C.Monitors I (Admissible.updateStale d)) (hb : C.UsesBits (SI.Within d K V S) b) :
    d ^ (K * (S - 1)) ≤ 2 ^ b := by
  rcases Nat.eq_zero_or_pos K with rfl | hk
  · simpa only [Nat.zero_mul, Nat.pow_zero] using (show 1 ≤ 2 ^ b from Nat.two_pow_pos b)
  rcases Nat.eq_zero_or_pos S with rfl | hs
  · simp only [Nat.zero_sub, Nat.mul_zero, Nat.pow_zero]
    exact Nat.two_pow_pos b
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (Nat.pow_le_pow_left (Nat.zero_le 1) _).trans (by rw [one_pow]; exact Nat.two_pow_pos b)
  refine le_trans ?_ (windows_snapshots_le_two_pow hi hk hs hd hv hc hb)
  have hc' : d ≤ K * (d - 1) + 1 := by
    have := Nat.mul_le_mul_right (d - 1) hk
    omega
  have he : K * (S - 1) = (K - 1) * (S - 1) + (S - 1) := by
    rw [← Nat.succ_mul, show (K - 1).succ = K by omega]
  rw [he, Nat.pow_add]
  refine Nat.mul_le_mul ((Nat.pow_le_pow_right hd h).trans ?_) (Nat.pow_le_pow_left hc' _)
  rw [Nat.mul_comm K, Nat.pow_mul]
  exact Nat.pow_le_pow_left (pow_half d) _

/--
For CC through SER, let the checker be correct on `Admissible.updateStale d`.
For `d ≤ V` and `(K - 1) * (S - 1) ≤ K * (d / 2)`, its states on `SI.Within d K V S`
require at least `K * ((S - 1) * Nat.log 2 d)` bits.
-/
theorem needsBits_keys (hi : Level.cc ≤ I) (hv : d ≤ V)
    (h : (K - 1) * (S - 1) ≤ K * (d / 2)) :
    NeedsBits I (Admissible.updateStale d) (SI.Within d K V S)
      (K * ((S - 1) * Nat.log 2 d)) := by
  intro C hc b hb
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  refine (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    (le_trans ?_ (pow_le_two_pow_keys hi hv h hc hb))
  rw [← Nat.mul_assoc, Nat.mul_comm, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hd.ne') _

/--
At staleness one, even one bit on `SI.Within 1 K V S` is unnecessary. The checker that always
accepts is correct on all of `Admissible.updateStale 1` for every level.
-/
theorem not_needsBits_one (I : Level) (K V S : ℕ) :
    ¬ NeedsBits I (Admissible.updateStale 1) (SI.Within 1 K V S) 1 := by
  intro h
  have hc := (trivial_monitors_stale_one (κ := ℕ) (ν := ℕ) I).mono
    (A' := Admissible.updateStale 1) (fun _ hl => ⟨hl.1.1, hl.2⟩)
  have hle := h _ hc 0 ⟨fun _ => 0, fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  omega

end IsolationMonitoring.Optimal.LowerBound
