module

public import IsolationMonitoring.Monitoring.Staleness.LowerBoundCausal
public import IsolationMonitoring.Monitoring.Forget.NewReader

/-!
# A lower bound of `d !` states for all six levels

## Inputs and prefixes

`Sessions.threeSessionInputs d` restricts `Admissible.stale d` to key 0 and values below `d`.
It permits at most three sessions, with identifiers 0, 1 and 2 only.
It permits at most `d + 2` arrivals and at most two operations per transaction.

`Sessions.distinguishingPrefixes I d` selects a finite family for each level and window.
For RC it selects `OneKey.writerPrefixes d`. For RA through SER it selects
`Sessions.optionalReadPrefixes (d - 1)`.

* `Sessions.prefixIndex N` pairs an optional read with an order of `N` writers.
  `Sessions.sessionPrefix` adds `Sessions.optionalRead` in session 2 to the writes in session 0.
* `Sessions.distinguishable_sessionPrefix` distinguishes all `(N + 1) * N !` choices for
  RA through SER with `d = N + 1`. Session 1 tests the writer order with `raCont`.
  For equal orders, `Sessions.readAfterWrite` tests the optional read in session 2.

## States

* `Sessions.exists_finite_monitors_threeSessionInputs` gives a correct finite checker
  on `threeSessionInputs d`. For `1 ≤ d`, `Sessions.factorial_le_card_threeSessionInputs`
  gives at least `d !` states for each such checker. For RA through SER,
  `Sessions.factorial_succ_le_card_of_ra_le` gives at least `(N + 1)!` states for a checker with a
  finite number of states that is correct on `threeSessionInputs (N + 1)`.
* For `1 ≤ d`, `Sessions.ncard_run_distinguishingPrefixes` counts exactly `d !` states on
  `distinguishingPrefixes I d` for each checker correct on `Admissible.stale d`.
  For `2 ≤ d`, the checker reaches infinitely many states on the full set.
  See `Staleness.infinite_image_stale`.
* For `1 ≤ d` and such a checker, `Sessions.factorial_le_ncard_of_distinguishingPrefixes_subset`
  gives at least `d !` members for each finite set that contains these states.

## Bits

The state type can be infinite. The first three items require `1 ≤ d`.

* `Sessions.usesBits_distinguishingPrefixes_iff` requires correctness on `threeSessionInputs d`.
  On `distinguishingPrefixes I d`, `b` bits suffice exactly when `d ! ≤ 2 ^ b`.
  `Sessions.half_mul_log_le_bits_distinguishingPrefixes` uses these same two sets.
  It gives `m * Nat.log 2 m ≤ b` for `m = d / 2`. Division rounds down.
* `Sessions.factorial_le_two_pow_threeSessionInputs` requires correctness on `threeSessionInputs d`
  and counts bits on this full finite set. It gives `d ! ≤ 2 ^ b`.
* `Sessions.factorial_le_two_pow_distinguishingPrefixes_of_monitors_stale` requires correctness
  on `Admissible.stale d` and gives `d ! ≤ 2 ^ b` on `distinguishingPrefixes I d`.
* For RA through SER, `Sessions.usesBits_optionalReadPrefixes_iff` requires correctness on
  `threeSessionInputs (N + 1)`. On `optionalReadPrefixes N`, `b` bits suffice exactly when
  `(N + 1)! ≤ 2 ^ b`.
* For RA through SER, `Sessions.factorial_succ_le_two_pow_of_monitors_stale` requires correctness
  on `Admissible.stale (N + 1)` and gives `(N + 1)! ≤ 2 ^ b` on `optionalReadPrefixes N`.
* `Sessions.factorial_min_le_two_pow` requires correctness on all inputs in `Admissible.stale d`
  with key 0 and values below `V`. This infinite set has no limit on sessions, input length
  or transaction size. Let `k = min d V`. For `1 ≤ k`, the bound on `distinguishingPrefixes I k`
  is `k ! ≤ 2 ^ b`.
* `Sessions.rc_usesBits_writerPrefixes_iff` requires RC correctness on `oneSessionInputs d`,
  the inputs in `threeSessionInputs d` with session 0 only. It counts bits on `writerPrefixes d`.
* For CC through SER, `Sessions.cc_usesBits_writerPrefixes_iff` requires correctness on
  `oneOperationInputs d`. These inputs in `threeSessionInputs d` use only sessions 0 and 1.
  Each transaction has one operation. The theorem counts bits on `writerPrefixes d`.
  `Sessions.cc_usesBits_writerPrefixes_iff_of_le_one` permits empty transactions in the
  correctness domain `atMostOneOperationInputs d` and counts bits on `writerPrefixes d`.

The restrictions for RC and for CC through SER give the exact threshold `d ! ≤ 2 ^ b`
on `writerPrefixes d`. The theorems `Sessions.exists_finite_monitors_oneSessionInputs`,
`Sessions.exists_finite_monitors_oneOperationInputs` and
`Sessions.exists_finite_monitors_atMostOneOperationInputs` give correct finite checkers.
-/

@[expose] public section

namespace IsolationMonitoring.Staleness.Sessions

open History OneKey OnlineChecker Forget
open scoped Nat

variable {N d V b : ℕ} {I : Level} {C : OnlineChecker ℕ ℕ}

/-! ### The prefixes and the probes -/

/-- The choice in session 2 and the order of the writers in session 0. -/
abbrev prefixIndex (N : ℕ) := Option (Fin N) × Equiv.Perm (Fin N)

/-- Session 2 reads one of the old values or has no transaction. -/
def optionalRead : Option (Fin N) → List (Arrival ℕ ℕ)
  | none => []
  | some x => [reader 2 0 x.val]

/-- The writers in session 0 and the optional read in session 2. -/
def sessionPrefix (p : prefixIndex N) : List (Arrival ℕ ℕ) := u p.2 ++ optionalRead p.1

/-- The first transaction of either probe writes `N`. It can first read an old value. -/
def probeWriter : Option (Fin N) → Txn ℕ ℕ
  | none => writeTxn N
  | some x => ⟨[.read 0 x.val, .write 0 N]⟩

/-- Session 2 writes the new value `N`. Its next transaction reads `y`. -/
def readAfterWrite (y : Fin N) : List (Arrival ℕ ℕ) :=
  [⟨2, writeTxn N⟩, reader 2 0 y.val]

/--
At most `d + 2` arrivals on key 0 in sessions 0, 1, and 2. Each value is below `d`.
Each transaction has at most two operations.
-/
def smallInput (d : ℕ) (l : List (Arrival ℕ ℕ)) : Prop :=
  l.length ≤ d + 2 ∧ ∀ a ∈ l, a.sid < 3 ∧ a.txn.ops.length ≤ 2 ∧
    ∀ o ∈ a.txn.ops, o.key = 0 ∧ o.val < d

/--
The inputs in `smallInput d` with arrival staleness `d`. At most three sessions can occur.
Only session identifiers 0, 1 and 2 are permitted.
-/
def threeSessionInputs (d : ℕ) (l : List (Arrival ℕ ℕ)) : Prop :=
  smallInput d l ∧ Admissible.stale d l

/-- All choices of the writer order and the optional read. -/
def optionalReadPrefixes (N : ℕ) (l : List (Arrival ℕ ℕ)) : Prop :=
  ∃ p : prefixIndex N, l = sessionPrefix p

/-- RC uses `d` writers. Each other level uses `d - 1` writers and an optional read. -/
def distinguishingPrefixes (I : Level) (d : ℕ) : List (Arrival ℕ ℕ) → Prop :=
  if I = .rc then writerPrefixes d else optionalReadPrefixes (d - 1)

/-! ### The finite set of inputs -/

/-- The bounds on arrivals, sessions, operations, keys, and values give a finite set. -/
theorem finite_threeSessionInputs (d : ℕ) : {l | threeSessionInputs d l}.Finite :=
  (finite_setOf_trace (Set.finite_singleton 0) (Set.finite_lt_nat d) (d + 2) 3 2).subset
    fun _ h => h.1

/-- A prefix of an input in the finite set is in the set. -/
theorem threeSessionInputs_of_prefix {p l : List (Arrival ℕ ℕ)} (hp : p <+: l)
    (hl : threeSessionInputs d l) : threeSessionInputs d p :=
  ⟨⟨hp.length_le.trans hl.1.1, fun a ha => hl.1.2 a (hp.subset ha)⟩, hl.2.of_prefix hp⟩

/-- The optional read leaves the versions in reverse writer order. -/
theorem versions_sessionPrefix (p : prefixIndex N) :
    versions (sessionPrefix p) 0 = (order p.2).reverse := by
  obtain ⟨_|x, π⟩ := p
  · simp [sessionPrefix, optionalRead, Window.versions_u]
  · simp [sessionPrefix, optionalRead, reader, versions_concat, Window.versions_u, Txn.lastWrite,
      Txn.bufAux]

/-- Each prefix with an optional read has arrival staleness `N + 1`. -/
theorem stale_sessionPrefix (p : prefixIndex N) : Admissible.stale (N + 1) (sessionPrefix p) := by
  obtain ⟨_|x, π⟩ := p
  · simpa [sessionPrefix, optionalRead] using Window.stale_u π (N + 1)
  · change Admissible.stale _ (u π ++ [reader 2 0 x.val])
    rw [reader, stale_append_read_iff, Window.versions_u, mem_take_reverse_order_iff]
    exact ⟨Window.stale_u π _, by omega⟩

/-- The writer prefix is in `threeSessionInputs d`. It uses only session 0 and one operation in each
transaction. -/
theorem threeSessionInputs_u (π : Equiv.Perm (Fin d)) : threeSessionInputs d (u π) := by
  refine ⟨⟨by simp, fun a ha => ?_⟩, Window.stale_u π d⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
  simp [writeTxn, (mem_order π).mp hv]

/-- The optional read adds at most one transaction to the writer prefix. -/
theorem length_optionalRead_le (z : Option (Fin N)) : (optionalRead z).length ≤ 1 := by
  cases z <;> simp [optionalRead]

/-- The prefix with an optional read belongs to the finite set. -/
theorem threeSessionInputs_sessionPrefix (p : prefixIndex N) :
    threeSessionInputs (N + 1) (sessionPrefix p) := by
  have hlen := length_optionalRead_le p.1
  refine ⟨⟨by simp [sessionPrefix]; omega, fun a ha => ?_⟩, stale_sessionPrefix p⟩
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨hs, ht, ho⟩ := (threeSessionInputs_u p.2).1.2 a ha
    exact ⟨hs, ht, fun o h => ⟨(ho o h).1, Nat.lt_succ_of_lt (ho o h).2⟩⟩
  · cases h : p.1 with
    | none => simp [h, optionalRead] at ha
    | some x =>
      obtain rfl : a = reader 2 0 x.val := by simpa [h, optionalRead] using ha
      simp [x.isLt.le]

/-- For `1 ≤ d`, each input in `distinguishingPrefixes I d` is in `threeSessionInputs d`. -/
theorem threeSessionInputs_of_distinguishingPrefixes (hd : 1 ≤ d) {l : List (Arrival ℕ ℕ)}
    (hl : distinguishingPrefixes I d l) : threeSessionInputs d l := by
  unfold distinguishingPrefixes at hl
  split at hl
  · obtain ⟨π, rfl⟩ := hl
    exact threeSessionInputs_u π
  · obtain _ | n := d
    · omega
    obtain ⟨p, rfl⟩ := hl
    exact threeSessionInputs_sessionPrefix p

/-- The orders and the optional reads give a finite family. -/
theorem finite_optionalReadPrefixes (N : ℕ) : {l | optionalReadPrefixes N l}.Finite := by
  simpa [optionalReadPrefixes, Set.range, eq_comm] using Set.finite_range (sessionPrefix (N := N))

/-- The set of prefixes in the bit bound is finite for each window size, including zero. -/
theorem finite_distinguishingPrefixes (I : Level) (d : ℕ) :
    {l | distinguishingPrefixes I d l}.Finite := by
  unfold distinguishingPrefixes
  split
  · exact finite_writerPrefixes d
  · exact finite_optionalReadPrefixes (d - 1)

/-! ### The two probes for RA through SER -/

/-- Both forms of the first transaction have the same last writes. -/
theorem lastWrite_probeWriter (z : Option (Fin N)) (k : ℕ) :
    (probeWriter z).lastWrite k = (writeTxn N).lastWrite k := by
  cases z <;> rfl

/-- After each prefix, the input with `probeWriter z` in some session has arrival staleness `N + 1`.
The transaction writes a new value and can read any of the old values before that write. -/
theorem stale_probeWriter (p : prefixIndex N) (z : Option (Fin N)) (s : ℕ) :
    Admissible.stale (N + 1) (sessionPrefix p ++ [⟨s, probeWriter z⟩]) := by
  have h := stale_sessionPrefix p
  rw [Admissible.stale_iff, differentiated_ofTrace_concat_iff, intConsistent_ofTrace_concat_iff,
    fresh_concat]
  refine ⟨⟨h.1.1, ?_⟩, ⟨h.1.intConsistent, ?_⟩, h.2, ?_⟩
  · intro a ha k v hw hw'
    change (probeWriter z).lastWrite k = some v at hw'
    rw [lastWrite_probeWriter] at hw'
    obtain ⟨rfl, rfl⟩ := lastWrite_writeTxn_eq_some hw'
    have hm := mem_versions.mpr ⟨a, ha, hw⟩
    rw [versions_sessionPrefix, List.mem_reverse] at hm
    exact notMem_order _ hm
  · cases z <;> rfl
  · cases z with
    | none => simp [probeWriter]
    | some x =>
      simp [probeWriter, Txn.extReads, Txn.extReadsAux, versions_sessionPrefix,
        mem_take_reverse_order_iff]
      omega

/-- After each prefix, the input with either probe in session 0, 1 or 2 is in
`threeSessionInputs (N + 1)`. Both probes write `N` and then read one of the `N` old versions in the
same session. -/
theorem threeSessionInputs_probe (p : prefixIndex N) (z : Option (Fin N)) (y : Fin N)
    {s : ℕ} (hs : s < 3) :
    threeSessionInputs (N + 1) (sessionPrefix p ++ [⟨s, probeWriter z⟩, reader s 0 y.val]) := by
  constructor
  · have hlen := length_optionalRead_le p.1
    refine ⟨by simp [sessionPrefix]; omega, fun a ha => ?_⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact (threeSessionInputs_sessionPrefix p).1.2 a ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · cases z with
        | none => simp [hs, probeWriter, writeTxn]
        | some x => simp [hs, probeWriter, x.isLt.le]
      · simp [hs, y.isLt.le]
  · rw [List.append_cons, reader, stale_append_read_iff]
    refine ⟨stale_probeWriter p z s, ?_⟩
    have hlen : (N :: (order p.2).reverse).length ≤ N + 1 := by simp [order]
    simp [versions_concat, lastWrite_probeWriter, versions_sessionPrefix,
      List.take_of_length_le hlen, mem_order]

/-- After each prefix, the input with the test of the writer order in session 1 is in
`threeSessionInputs (N + 1)`. -/
theorem threeSessionInputs_raCont (p : prefixIndex N) (x y : Fin N) :
    threeSessionInputs (N + 1) (sessionPrefix p ++ raCont x y N) :=
  threeSessionInputs_probe p (some x) y (s := 1) (by omega)

/-- After each prefix, the input with the test of the optional read in session 2 is in
`threeSessionInputs (N + 1)`. -/
theorem threeSessionInputs_readAfterWrite (p : prefixIndex N) (y : Fin N) :
    threeSessionInputs (N + 1) (sessionPrefix p ++ readAfterWrite y) :=
  threeSessionInputs_probe p none y (s := 2) (Nat.lt_succ_self 2)

/-! ### Verdicts for RA through SER -/

/--
For RA through SER, the optional read in session 2 preserves the test of the writer order in
session 1: the history satisfies the level exactly when `x` is before `y`. The read can move to the
end of the input because it has a separate session.
-/
theorem sat_raCont_iff_of_optionalRead (hi : .ra ≤ I) (π : Equiv.Perm (Fin N))
    (z : Option (Fin N)) (x y : Fin N) :
    ofTrace (sessionPrefix (z, π) ++ raCont x y N) ⊨ I ↔ ltOf (order π) x y := by
  have hx := (mem_order π).mpr x.isLt
  have hy := (mem_order π).mpr y.isLt
  have hk : OneKey (u π ++ raCont x y N) :=
    oneKey_raCont (nodup_order π) hx hy (notMem_order π)
  refine Iff.trans ?_ (sat_raCont_iff hi (nodup_order π) hx hy (notMem_order π))
  cases z with
  | none => simp [sessionPrefix, optionalRead, u]
  | some z =>
    have hs : ∀ a ∈ u π ++ raCont x y N, a.sid ≠ 2 := fun a ha => Nat.ne_of_lt (hk.2 a ha).1
    refine Iff.trans ?_ (sat_reader_iff (k := 0) (v := z.val) hk.1.1 hs)
    refine sat_congr ?_ ?_ (differentiated_reader hk.1.1) <;> intro s <;>
      rcases eq_or_ne 2 s with rfl | h <;>
      simp [session_ofTrace, sessionPrefix, optionalRead, raCont, u, List.filter_cons, *]

/-- Without an initial read, the new writer can run before all writers of session 0. Thus the
history satisfies SER. -/
theorem ser_readAfterWrite_none (π : Equiv.Perm (Fin N)) (y : Fin N) :
    ofTrace (sessionPrefix (none, π) ++ readAfterWrite y) ⊨ .ser := by
  have hd := (threeSessionInputs_readAfterWrite (none, π) y).2.1.1
  have hy := (mem_order π).mpr y.isLt
  simp only [sessionPrefix, u, optionalRead, List.append_nil, readAfterWrite] at hd ⊢
  generalize order π = p at hd hy ⊢
  obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem hy
  refine sat_ser_of_exec (l' := ⟨2, writeTxn N⟩ :: (writes q₁ ++ ⟨0, writeTxn y⟩ ::
    reader 2 0 y.val :: writes q₂)) (fun s => ?_) hd ?_
  · by_cases h₀ : 0 = s
    · subst s
      simp [writes, List.filter_map, Function.comp_def]
    · by_cases h₂ : 2 = s <;> simp [writes, List.filter_map, Function.comp_def, h₀, h₂]
  · simp only [List.map_append, List.map_cons, execAll_append, execAll_writes, execAll,
      Txn.exec, writeTxn, reader, runOps, Function.update_self, ite_true, Option.bind_some,
      Option.isSome_some]

/-- If `x` is before `y`, the read of `x` and the new writer can run between the two writers. Thus
the history satisfies SER. -/
theorem ser_readAfterWrite_of_ltOf (π : Equiv.Perm (Fin N)) (x y : Fin N)
    (hxy : ltOf (order π) x y) :
    ofTrace (sessionPrefix (some x, π) ++ readAfterWrite y) ⊨ .ser := by
  have hd := (threeSessionInputs_readAfterWrite (some x, π) y).2.1.1
  have hp := nodup_order π
  simp only [sessionPrefix, u, optionalRead, readAfterWrite] at hd ⊢
  generalize order π = p at hd hp hxy ⊢
  obtain ⟨q₁, r, rfl⟩ := List.append_of_mem hxy.1
  obtain ⟨q₂, q₃, rfl⟩ := List.append_of_mem ((ltOf_append_cons_right hp).mp hxy)
  refine sat_ser_of_exec (l' := writes q₁ ++ ⟨0, writeTxn x⟩ :: reader 2 0 x.val ::
    ⟨2, writeTxn N⟩ :: (writes q₂ ++ ⟨0, writeTxn y⟩ :: reader 2 0 y.val :: writes q₃))
    (fun s => ?_) hd ?_
  · by_cases h₀ : 0 = s
    · subst s
      simp [writes, List.filter_map, Function.comp_def]
    · by_cases h₂ : 2 = s <;> simp [writes, List.filter_map, Function.comp_def, h₀, h₂]
  · simp only [List.map_append, List.map_cons, execAll_append, execAll_writes, execAll,
      Txn.exec, writeTxn, reader, runOps, Function.update_self, ite_true, Option.bind_some,
      Option.isSome_some]

/--
Two reads of `y` in session 2 force a cycle. The first read puts the writer of `y` before
the new writer. For the second read, RA requires the new writer to precede the writer of `y`.
Thus the history violates RA.
-/
theorem not_ra_readAfterWrite_same (π : Equiv.Perm (Fin N)) (y : Fin N) :
    ¬ ofTrace (sessionPrefix (some y, π) ++ readAfterWrite y) ⊨ .ra := by
  have hd := (threeSessionInputs_readAfterWrite (some y, π) y).2.1.1
  simp only [sessionPrefix, optionalRead, u, readAfterWrite, List.append_assoc,
    List.cons_append, List.nil_append] at hd ⊢
  let H := ofTrace (writes (order π) ++
    [reader 2 0 y.val, ⟨2, writeTxn N⟩, reader 2 0 y.val])
  let w : TxnId := ⟨0, (order π).idxOf y.val⟩
  have hy := (mem_order π).mpr y.isLt
  have hs : H.session 2 = [⟨[.read 0 y]⟩, writeTxn N, ⟨[.read 0 y]⟩] := by
    unfold H
    rw [session_writes_append]
    simp
  have hr₀ : (H.toAbs.reads ⟨2, 0⟩)[0]? = some (0, w) :=
    reads_of_single_read hd hy (by rw [txn, hs]; rfl)
  have hr₂ : (H.toAbs.reads ⟨2, 2⟩)[0]? = some (0, w) :=
    reads_of_single_read hd hy (by rw [txn, hs]; rfl)
  have ht : H.toAbs.Writes ⟨2, 1⟩ 0 := by
    rw [toAbs_writes_iff, txn, hs]
    exact writes_writeTxn
  have h₁ : H.so ⟨2, 0⟩ ⟨2, 1⟩ := ⟨rfl, Nat.zero_lt_one, by rw [mem_def, hs]; simp⟩
  have h₂ : H.so ⟨2, 1⟩ ⟨2, 2⟩ := ⟨rfl, Nat.lt_succ_self 1, by rw [mem_def, hs]; simp⟩
  rintro ⟨co, hco⟩
  have := hco.strictTotal
  have ha : co w ⟨2, 0⟩ := hco.rel_le _ _ (Or.inr (AbsHistory.wr_of_getElem? hr₀))
  have hb : co ⟨2, 0⟩ ⟨2, 1⟩ := hco.rel_le _ _ (Or.inl h₁)
  have hc : co ⟨2, 1⟩ w := hco.ax _ 0 _ _ _ hr₂ (by simp [w]) ht (Or.inl h₂)
  exact Std.Irrefl.irrefl (r := co) w (IsTrans.trans _ _ _ (IsTrans.trans _ _ _ ha hb) hc)

/-! ### Distinguishability and the count for RA through SER -/

/-- Let the history of a choice `z` with the probe `readAfterWrite y` satisfy SER. Then, for RA
through SER, the choice `z` and an initial read of `y` give distinguishable prefixes. -/
theorem distinguishable_of_ser_readAfterWrite (hi : .ra ≤ I) (π : Equiv.Perm (Fin N))
    (z : Option (Fin N)) (y : Fin N)
    (hs : ofTrace (sessionPrefix (z, π) ++ readAfterWrite y) ⊨ .ser) :
    Distinguishable I (threeSessionInputs (N + 1))
      (sessionPrefix (z, π)) (sessionPrefix (some y, π)) := by
  refine ⟨readAfterWrite y, threeSessionInputs_readAfterWrite _ y,
    threeSessionInputs_readAfterWrite _ y, fun he => ?_⟩
  exact not_ra_readAfterWrite_same π y ((he.mp (hs.mono (Level.le_ser I))).mono hi)

/--
For RA through SER, different orders or different choices of the optional read give prefixes that
are distinguishable on `threeSessionInputs (N + 1)`. For equal writer orders and two different
initial reads, the probe reads the value that session 0 wrote later.
-/
theorem distinguishable_sessionPrefix (hi : .ra ≤ I) (p q : prefixIndex N) (hne : p ≠ q) :
    Distinguishable I (threeSessionInputs (N + 1)) (sessionPrefix p) (sessionPrefix q) := by
  obtain ⟨z, π⟩ := p
  obtain ⟨t, σ⟩ := q
  by_cases he : π = σ
  · subst σ
    cases z with
    | none =>
      cases t with
      | none => exact absurd rfl hne
      | some y =>
        exact distinguishable_of_ser_readAfterWrite hi π none y (ser_readAfterWrite_none π y)
    | some x =>
      cases t with
      | none =>
        exact distinguishable_symm
          (distinguishable_of_ser_readAfterWrite hi π none x (ser_readAfterWrite_none π x))
      | some y =>
        have hxy : x ≠ y := by rintro rfl; exact absurd rfl hne
        rcases ltOf_total ((mem_order π).mpr x.isLt) ((mem_order π).mpr y.isLt)
            (Fin.val_ne_of_ne hxy) with h | h
        · exact distinguishable_of_ser_readAfterWrite hi π (some x) y
            (ser_readAfterWrite_of_ltOf π x y h)
        · exact distinguishable_symm
            (distinguishable_of_ser_readAfterWrite hi π (some y) x
              (ser_readAfterWrite_of_ltOf π y x h))
  · obtain ⟨x, y, hπ, hσ⟩ := exists_ltOf_of_ne he
    refine ⟨raCont x y N, threeSessionInputs_raCont _ x y, threeSessionInputs_raCont _ x y,
      fun eq => ?_⟩
    rw [sat_raCont_iff_of_optionalRead hi π z, sat_raCont_iff_of_optionalRead hi σ t] at eq
    exact hσ (eq.mp hπ)

/-- Each of the `N !` orders permits `N + 1` choices for the optional read. -/
theorem card_prefixIndex (N : ℕ) : Fintype.card (prefixIndex N) = (N + 1)! := by
  simp [prefixIndex, Fintype.card_perm, Nat.factorial_succ]

/-- For RA through SER, a checker that is correct on `threeSessionInputs (N + 1)` reaches a
different state for each choice of order and optional read. -/
theorem injective_run_sessionPrefix (hi : .ra ≤ I)
    (hC : C.Monitors I (threeSessionInputs (N + 1))) :
    Function.Injective (fun p : prefixIndex N => C.run (sessionPrefix p)) :=
  hC.injective_run_of_distinguishable sessionPrefix (distinguishable_sessionPrefix hi)

/-- For RA through SER, a checker with a finite number of states that is correct on
`threeSessionInputs (N + 1)` has at least `(N + 1)!` states. -/
theorem factorial_succ_le_card_of_ra_le [Fintype C.State] (hi : .ra ≤ I)
    (hC : C.Monitors I (threeSessionInputs (N + 1))) : (N + 1)! ≤ Fintype.card C.State := by
  rw [← card_prefixIndex]
  exact Fintype.card_le_of_injective _ (injective_run_sessionPrefix hi hC)

/--
For RA through SER, let a checker be correct on `threeSessionInputs (N + 1)`. Then `b` bits suffice
on `optionalReadPrefixes N` exactly when `(N + 1)! ≤ 2 ^ b`. The theorems
`injective_run_sessionPrefix` and `card_prefixIndex` give the exact number of states
on these prefixes, namely `(N + 1)!`.
-/
theorem usesBits_optionalReadPrefixes_iff (hi : .ra ≤ I)
    (hC : C.Monitors I (threeSessionInputs (N + 1))) :
    C.UsesBits (optionalReadPrefixes N) b ↔ (N + 1)! ≤ 2 ^ b := by
  rw [← card_prefixIndex]
  exact ⟨fun hb => hC.card_le_two_pow_of_distinguishable sessionPrefix (fun p => ⟨p, rfl⟩)
    (distinguishable_sessionPrefix hi) hb, C.usesBits_of_card_le sessionPrefix⟩

/-- For RA through SER, let a checker be correct on `Admissible.stale (N + 1)`. If it keeps its
states on `optionalReadPrefixes N` in `b` bits, then `(N + 1)! ≤ 2 ^ b`. -/
theorem factorial_succ_le_two_pow_of_monitors_stale (hi : .ra ≤ I)
    (hC : C.Monitors I (Admissible.stale (N + 1))) (hb : C.UsesBits (optionalReadPrefixes N) b) :
    (N + 1)! ≤ 2 ^ b :=
  (usesBits_optionalReadPrefixes_iff hi (hC.mono fun _ h => h.2)).mp hb

/-! ### The probe for RC -/

/-- After `d` writers, the input with the RC probe is in `threeSessionInputs d`. The probe uses one
session and two operations in its reader. -/
theorem threeSessionInputs_rcCont (π : Equiv.Perm (Fin d)) (x y : Fin d) :
    threeSessionInputs d (u π ++ rcCont x y) := by
  refine ⟨⟨by simp [rcCont], fun a ha => ?_⟩, (Window.stale_rcCont_iff π x y).mpr (by omega)⟩
  rcases List.mem_append.mp ha with ha | ha
  · exact (threeSessionInputs_u π).1.2 a ha
  · obtain rfl := List.mem_singleton.mp ha
    simp

/-- The inputs in `threeSessionInputs d` that use only session 0. -/
def oneSessionInputs (d : ℕ) (l : List (Arrival ℕ ℕ)) : Prop :=
  threeSessionInputs d l ∧ ∀ a ∈ l, a.sid = 0

/-- After `d` writers, the input with the RC probe is in `oneSessionInputs d`. -/
theorem oneSessionInputs_rcCont (π : Equiv.Perm (Fin d)) (x y : Fin d) :
    oneSessionInputs d (u π ++ rcCont x y) := by
  have hs := oneSession_rcCont (nodup_order π) ((mem_order π).mpr x.isLt)
    ((mem_order π).mpr y.isLt)
  exact ⟨threeSessionInputs_rcCont π x y, fun a ha => (hs.2 a ha).1⟩

/-- At RC, different writer orders are distinguishable with session 0 alone. -/
theorem distinguishable_oneSessionInputs {π σ : Equiv.Perm (Fin d)} (hne : π ≠ σ) :
    Distinguishable .rc (oneSessionInputs d) (u π) (u σ) := by
  obtain ⟨x, y, _, _, _, diff⟩ :=
    Window.exists_distinguishing_orderProbe (I := .rc) (d := d) (V := d) le_rfl le_rfl hne
  exact ⟨rcCont x y, oneSessionInputs_rcCont π x y, oneSessionInputs_rcCont σ x y, diff⟩

/-- At RC, the writer orders of size `d` are distinguishable on the full finite set. -/
theorem distinguishable_rc {π σ : Equiv.Perm (Fin d)} (hne : π ≠ σ) :
    Distinguishable .rc (threeSessionInputs d) (u π) (u σ) :=
  Targets.distinguishable_mono (fun _ h => h.1) (distinguishable_oneSessionInputs hne)

/-! ### The bounds for all levels -/

/-- Each level has a correct checker with a finite number of states on this set. -/
theorem exists_finite_monitors_threeSessionInputs (I : Level) (d : ℕ) :
    ∃ C : OnlineChecker ℕ ℕ, Finite C.State ∧ C.Monitors I (threeSessionInputs d) :=
  exists_finite_monitors I (fun _ _ hp hl => threeSessionInputs_of_prefix hp hl)
    (finite_threeSessionInputs d)

/-- Let `1 ≤ d`. For each level, a checker with a finite number of states that is correct on
`threeSessionInputs d` has at least `d !` states. -/
theorem factorial_le_card_threeSessionInputs [Fintype C.State] (hd : 1 ≤ d)
    (hC : C.Monitors I (threeSessionInputs d)) : d ! ≤ Fintype.card C.State := by
  obtain _ | n := d
  · omega
  by_cases h : I = .rc
  · subst I
    exact factorial_le_card_of_distinguishable hC fun _ _ he => distinguishable_rc he
  · exact factorial_succ_le_card_of_ra_le (Level.ra_le_of_ne_rc h) hC

/--
Let `1 ≤ d`. For each level, a checker that is correct on `Admissible.stale d` reaches exactly `d !`
states on `distinguishingPrefixes I d`.
For `2 ≤ d`, it reaches infinitely many states on all of `Admissible.stale d`.
Thus the finite count applies only to the family. See `Staleness.infinite_image_stale`.
-/
theorem ncard_run_distinguishingPrefixes (hd : 1 ≤ d) (hC : C.Monitors I (Admissible.stale d)) :
    (C.run '' {l | distinguishingPrefixes I d l}).ncard = d ! := by
  by_cases h : I = .rc
  · subst I
    exact Window.ncard_run_writerPrefixes (N := d) le_rfl hC
  · obtain _ | n := d
    · omega
    rw [distinguishingPrefixes, ite_eq_right h]
    have hi := injective_run_sessionPrefix (N := n) (Level.ra_le_of_ne_rc h)
      (hC.mono fun _ h => h.2)
    have hc := Set.ncard_range_of_injective hi
    rw [Set.range_comp', Nat.card_eq_fintype_card, card_prefixIndex] at hc
    simpa [optionalReadPrefixes, Set.range, eq_comm] using hc

/-- Let `1 ≤ d`, and let a checker be correct on `Admissible.stale d`. Then each finite set that
contains its states on `distinguishingPrefixes I d` has at least `d !` members. -/
theorem factorial_le_ncard_of_distinguishingPrefixes_subset (hd : 1 ≤ d)
    (hC : C.Monitors I (Admissible.stale d)) {S : Set C.State} (hS : S.Finite)
    (h : C.run '' {l | distinguishingPrefixes I d l} ⊆ S) : d ! ≤ S.ncard :=
  (ncard_run_distinguishingPrefixes hd hC).symm.trans_le (Set.ncard_le_ncard h hS)

/-- Let `1 ≤ d`, and let a checker be correct for one of the six levels on `threeSessionInputs d`.
Then its states on `distinguishingPrefixes I d` fit in `b` bits exactly when `d ! ≤ 2 ^ b`. -/
theorem usesBits_distinguishingPrefixes_iff (hd : 1 ≤ d)
    (hC : C.Monitors I (threeSessionInputs d)) :
    C.UsesBits (distinguishingPrefixes I d) b ↔ d ! ≤ 2 ^ b := by
  obtain _ | n := d
  · omega
  by_cases h : I = .rc
  · subst I
    exact Window.usesBits_writerPrefixes_iff_of_distinguishable hC fun _ _ he =>
      distinguishable_rc he
  · rw [distinguishingPrefixes, ite_eq_right h]
    exact usesBits_optionalReadPrefixes_iff (Level.ra_le_of_ne_rc h) hC

/-- Let `1 ≤ d`, and let a checker be correct on `threeSessionInputs d`. If it keeps its states on
this full finite set in `b` bits, then `d ! ≤ 2 ^ b`. -/
theorem factorial_le_two_pow_threeSessionInputs (hd : 1 ≤ d)
    (hC : C.Monitors I (threeSessionInputs d)) (hb : C.UsesBits (threeSessionInputs d) b) :
    d ! ≤ 2 ^ b :=
  (usesBits_distinguishingPrefixes_iff hd hC).mp
    (hb.mono fun _ h => threeSessionInputs_of_distinguishingPrefixes hd h)

/-- Let `1 ≤ d`, and let a checker be correct on `Admissible.stale d`. If it keeps its states on
`distinguishingPrefixes I d` in `b` bits, then `d ! ≤ 2 ^ b`. -/
theorem factorial_le_two_pow_distinguishingPrefixes_of_monitors_stale (hd : 1 ≤ d)
    (hC : C.Monitors I (Admissible.stale d)) (hb : C.UsesBits (distinguishingPrefixes I d) b) :
    d ! ≤ 2 ^ b :=
  (usesBits_distinguishingPrefixes_iff hd (hC.mono fun _ h => h.2)).mp hb

/-- Let `1 ≤ d`, and let a checker be correct on `threeSessionInputs d`. With `m = d / 2`, its
states on `distinguishingPrefixes I d` require at least `m * Nat.log 2 m` bits. -/
theorem half_mul_log_le_bits_distinguishingPrefixes (hd : 1 ≤ d)
    (hC : C.Monitors I (threeSessionInputs d)) (hb : C.UsesBits (distinguishingPrefixes I d) b) :
    d / 2 * Nat.log 2 (d / 2) ≤ b :=
  half_mul_log_le_of_factorial_le ((usesBits_distinguishingPrefixes_iff hd hC).mp hb)

/-- Let `k = min d V` and `1 ≤ k`. Let a checker be correct on the inputs of `Admissible.stale d`
with key 0 and values below `V`. If it keeps its states on `distinguishingPrefixes I k` in `b` bits,
then `k ! ≤ 2 ^ b`. -/
theorem factorial_min_le_two_pow (hm : 1 ≤ min d V)
    (hC : C.Monitors I (fun l => Admissible.stale d l ∧ SingleSession.BoundedInput 1 V l))
    (hb : C.UsesBits (distinguishingPrefixes I (min d V)) b) : (min d V)! ≤ 2 ^ b := by
  refine (usesBits_distinguishingPrefixes_iff hm (hC.mono ?_)).mp hb
  intro l hl
  refine ⟨hl.2.mono (min_le_left d V), fun a ha o ho => ?_⟩
  obtain ⟨hk, hv⟩ := (hl.1.2 a ha).2.2 o ho
  exact ⟨by rw [hk]; exact Nat.zero_lt_one, hv.trans_le (min_le_right d V)⟩

/-! ### Smaller sets of inputs for RC and for CC through SER -/

/-- For each `d`, a correct finite checker exists for RC on `oneSessionInputs d`. -/
theorem exists_finite_monitors_oneSessionInputs (d : ℕ) :
    ∃ C : OnlineChecker ℕ ℕ, Finite C.State ∧ C.Monitors .rc (oneSessionInputs d) := by
  obtain ⟨C, hf, hC⟩ := exists_finite_monitors_threeSessionInputs .rc d
  exact ⟨C, hf, hC.mono fun _ h => h.1⟩

/-- Let a checker be correct for RC on `oneSessionInputs d`. Then `b` bits suffice on
`writerPrefixes d` exactly when `d ! ≤ 2 ^ b`. -/
theorem rc_usesBits_writerPrefixes_iff (hC : C.Monitors .rc (oneSessionInputs d)) :
    C.UsesBits (writerPrefixes d) b ↔ d ! ≤ 2 ^ b :=
  Window.usesBits_writerPrefixes_iff_of_distinguishable hC fun _ _ h =>
    distinguishable_oneSessionInputs h

/-- The inputs in `threeSessionInputs d` that use only sessions 0 and 1. Each transaction has at
most one operation. -/
def atMostOneOperationInputs (d : ℕ) (l : List (Arrival ℕ ℕ)) : Prop :=
  threeSessionInputs d l ∧ ∀ a ∈ l, a.sid < 2 ∧ a.txn.ops.length ≤ 1

/-- The inputs in `threeSessionInputs d` that use only sessions 0 and 1. Each transaction has
exactly one operation. -/
def oneOperationInputs (d : ℕ) (l : List (Arrival ℕ ℕ)) : Prop :=
  threeSessionInputs d l ∧ ∀ a ∈ l, a.sid < 2 ∧ a.txn.ops.length = 1

/-- An input with one operation per transaction satisfies the upper bound of one. -/
theorem oneOperationInputs.atMost {l : List (Arrival ℕ ℕ)} (h : oneOperationInputs d l) :
    atMostOneOperationInputs d l :=
  ⟨h.1, fun a ha => ⟨(h.2 a ha).1, (h.2 a ha).2.le⟩⟩

/-- For each `d` and level, a correct finite checker exists on `atMostOneOperationInputs d`. -/
theorem exists_finite_monitors_atMostOneOperationInputs (I : Level) (d : ℕ) :
    ∃ C : OnlineChecker ℕ ℕ, Finite C.State ∧ C.Monitors I (atMostOneOperationInputs d) := by
  obtain ⟨C, hf, hC⟩ := exists_finite_monitors_threeSessionInputs I d
  exact ⟨C, hf, hC.mono fun _ h => h.1⟩

/-- For each `d` and level, a correct finite checker exists on `oneOperationInputs d`. -/
theorem exists_finite_monitors_oneOperationInputs (I : Level) (d : ℕ) :
    ∃ C : OnlineChecker ℕ ℕ, Finite C.State ∧ C.Monitors I (oneOperationInputs d) := by
  obtain ⟨C, hf, hC⟩ := exists_finite_monitors_atMostOneOperationInputs I d
  exact ⟨C, hf, hC.mono fun _ h => h.atMost⟩

/-- After `d` writers, the input with the two separate reads is in `oneOperationInputs d`. -/
theorem oneOperationInputs_separateReads (π : Equiv.Perm (Fin d)) (x y : Fin d) :
    oneOperationInputs d (u π ++ Window.separateReads x y) := by
  have h := Window.twoSessionInputs_separateReads π x y le_rfl le_rfl
  have hs : ∀ a ∈ u π ++ Window.separateReads x y, a.sid < 2 ∧ a.txn.ops.length = 1 := by
    refine List.forall_mem_append.mpr ⟨?_, by simp [Window.separateReads]⟩
    intro a ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨by simp, rfl⟩
  refine ⟨⟨⟨h.2.1.1, fun a ha => ?_⟩, h.2.2.1⟩, hs⟩
  obtain ⟨hsid, hlen⟩ := hs a ha
  exact ⟨by omega, by omega, fun o ho => ⟨(h.1.2 a ha).2 o ho, (h.2.2.2 a ha o ho).2⟩⟩

/-- For CC through SER, let a checker be correct on `oneOperationInputs d`. Then `b` bits suffice on
`writerPrefixes d` exactly when `d ! ≤ 2 ^ b`. -/
theorem cc_usesBits_writerPrefixes_iff (hi : .cc ≤ I) (hC : C.Monitors I (oneOperationInputs d)) :
    C.UsesBits (writerPrefixes d) b ↔ d ! ≤ 2 ^ b :=
  Window.usesBits_writerPrefixes_iff_of_distinguishable hC fun _ _ h =>
    Window.distinguishable_of_separateReads hi oneOperationInputs_separateReads h

/-- For CC through SER, the threshold of `cc_usesBits_writerPrefixes_iff` holds for a checker that
is correct on `atMostOneOperationInputs d`. This set also permits empty transactions. -/
theorem cc_usesBits_writerPrefixes_iff_of_le_one (hi : .cc ≤ I)
    (hC : C.Monitors I (atMostOneOperationInputs d)) :
    C.UsesBits (writerPrefixes d) b ↔ d ! ≤ 2 ^ b :=
  cc_usesBits_writerPrefixes_iff hi (hC.mono fun _ h => h.atMost)

end IsolationMonitoring.Staleness.Sessions
