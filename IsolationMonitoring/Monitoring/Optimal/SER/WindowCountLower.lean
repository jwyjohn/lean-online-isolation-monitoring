module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowExactProbes
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountLower

/-!
# Paths between writers in successive rounds

The family `SI.Front.rounds` assigns a writer session to each key in two groups of `m` keys.
Each input uses at most `2 * m` keys, at most `2 * m` sessions and at most `d` values.
Every anti-dependency goes to a later round. Inside a round, a path can only be
one selected read from the first group to the second group.

* `sat_rounds` proves SER for every choice of reads.
* `roundProbe_iff` tests one choice at any level from CC to SER.

The lower bounds count bits for codes of states reached on `SI.Within d K V S`.
Each checker must be correct at its level on all of `Admissible.updateStale d`.

* For `2 * m ≤ K`, `2 * m ≤ S` and `d ≤ V`, `needsBits_rounds` gives
  `(d - 1) * m ^ 2` bits at each level from CC to SER.
* For `K ≤ S` and `d ≤ V`, `needsBits_paths_of_le` uses two groups of `K / 2` keys.
  The theorem `needsBits_paths` gives this bound for SER under the same conditions.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open History Staleness Relation OnlineChecker Admissible SI.Front

variable {I : Level} {d m K V S k v : ℕ} {F : Choices d m} {x y : TxnId}

private theorem rounds_writer :
    (ofTrace (rounds F d)).writer? k v = some x ↔
      x ∈ ofTrace (rounds F d) ∧ k = x.sid ∧ v = x.idx := by
  rw [writer?_eq_some_iff (noBlind_rounds F d).1.1]
  refine and_congr_right fun hx => ?_
  rw [rounds_txn hx]
  constructor
  · intro hw
    have hk := round_writes.mp (Txn.writes_of_lastWrite hw)
    rw [hk] at hw
    exact ⟨hk, Option.some.inj (hw.symm.trans round_last)⟩
  · rintro ⟨rfl, rfl⟩
    exact round_last

private theorem rounds_wr (h : (ofTrace (rounds F d)).toAbs.wrK k x y) :
    k = x.sid ∧ ((x.sid = y.sid ∧ y.idx = x.idx + 1) ∨
      (selected F y.sid y.idx x.sid = true ∧ x.idx = y.idx)) := by
  have hy : y ∈ ofTrace (rounds F d) := (mem_of_rel (Or.inr h.wr)).2
  obtain ⟨_, hv, hw⟩ := mem_toAbs_reads.mp h
  obtain ⟨_, hk, he⟩ := rounds_writer.mp hw
  rw [rounds_txn hy, hk, he] at hv
  exact ⟨hk, round_reads.mp hv⟩

private theorem rounds_child (h : (ofTrace (rounds F d)).toAbs.Child k x y) :
    k = y.sid ∧ y.idx = x.idx + 1 := by
  have hw := h.writes
  rw [toAbs_writes_iff, rounds_txn (mem_of_toAbs_writes h.writes)] at hw
  have hk := round_writes.mp hw
  obtain ⟨he, ⟨_, hr⟩ | ⟨hs, _⟩⟩ := rounds_wr h.wrK
  · exact ⟨hk, hr⟩
  · have := selected_bounds hs
    omega

/-- A path must advance the round or follow one selected read. -/
private def Later (F : Choices d m) (x y : TxnId) : Prop :=
  x.idx < y.idx ∨ (x.idx = y.idx ∧ selected F y.sid y.idx x.sid = true)

private theorem rounds_edge (h : (ofTrace (rounds F d)).toAbs.serGraph x y) : Later F x y := by
  rcases h with (hs | hw) | ⟨u, a, hr, hc, hn⟩
  · exact .inl hs.2.1
  · obtain ⟨_, hk⟩ := AbsHistory.wr_iff.mp hw
    rcases (rounds_wr hk).2 with ⟨_, hr⟩ | ⟨ht, hr⟩
    · exact .inl (by omega)
    · exact .inr ⟨hr, ht⟩
  · obtain ⟨hk, hy⟩ := rounds_child hc
    obtain ⟨he, ⟨hs, hx⟩ | ⟨_, hx⟩⟩ := rounds_wr hr
    · exact (hn (congrArg₂ TxnId.mk (hk.symm.trans (he.trans hs)) (hy.trans hx.symm))).elim
    · exact .inl (by omega)

private theorem rounds_path (p : TransGen (ofTrace (rounds F d)).toAbs.serGraph x y) :
    Later F x y := by
  induction p with
  | single h => exact rounds_edge h
  | tail _ h ih =>
    rcases ih with hu | ⟨hu, hs⟩ <;> rcases rounds_edge h with hv | ⟨hv, ht⟩
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · have := selected_bounds hs
      have := selected_bounds ht
      omega

/-- All choices of the reads in the rounds satisfy SER. -/
theorem sat_rounds (F : Choices d m) : ofTrace (rounds F d) ⊨ .ser := by
  apply (noBlind_rounds F d).sat_ser_iff.mpr
  refine ⟨fun x hp => ?_⟩
  rcases rounds_path hp with h | ⟨_, hs⟩
  · exact Nat.lt_irrefl _ h
  · have := selected_bounds hs
    omega

private theorem retained (F : Choices d m) (hk : k < 2*m) (hv : v < d) :
    v ∈ (versions (rounds F d) k).take d := by
  rw [List.take_of_length_le (length_versions_le (noBlind_rounds F d).1.1 (names_rounds F) k)]
  exact mem_versions.mpr ⟨_, mem_rounds.mpr ⟨v, hv, k, hk, rfl⟩, round_last⟩

private theorem probe_ser (F : Choices d m) (t : Fin (d - 1)) (i j : Fin m) :
    updateStale d (rounds F d ++ roundProbe t i j) ∧
      (F t i j = false → ofTrace (rounds F d ++ roundProbe t i j) ⊨ .ser) := by
  have ha := (within_rounds F le_rfl le_rfl le_rfl).1
  have he : (serChecker.run (rounds F d) : Option Core).isSome :=
    (SER.monitors_noBlindOverwrite _ ha.1).mpr (sat_rounds F)
  obtain ⟨b, hr⟩ := Option.isSome_iff_exists.mp he
  have h : Accepted (rounds F d) b := ⟨ha.1.resolvedUpdate, hr⟩
  have hp := writer_probe (t := (i.val, t.val)) (x := (m+j.val, t.val+1)) (s := 2*m)
    h ha.2 (retained F (by omega) (by omega)) (retained F (by omega) (by omega))
    (fun a hx => (names_rounds F a hx).1.ne)
  refine ⟨hp.1, fun hb => hp.2.mpr ?_⟩
  apply Bool.eq_false_iff.mpr
  intro hy
  obtain ⟨u, w, hu, hw, path⟩ := (h.model.reach _ _).mp hy
  obtain ⟨_, hk, hv⟩ := rounds_writer.mp (show
    (ofTrace (rounds F d)).writer? (m+j.val) (t.val+1) = some w from hw)
  have ht : (ofTrace (rounds F d)).writer? i.val t.val = some ⟨i.val, t.val⟩ :=
    rounds_writer.mpr ⟨rounds_mem.mpr ⟨by dsimp; omega, by dsimp; omega⟩, rfl, rfl⟩
  obtain ⟨hu₁, hu₂⟩ := rounds_child (hu.child ht)
  change i.val = u.sid at hu₁
  change u.idx = t.val + 1 at hu₂
  rcases reflTransGen_iff_eq_or_transGen.mp path with rfl | p
  · omega
  rcases rounds_path p with hlt | ⟨_, hs⟩
  · omega
  rw [← hk, ← hv, ← hu₁, selected_bit, hb] at hs
  contradiction

private theorem probe_not_cc (F : Choices d m) (t : Fin (d - 1)) (i j : Fin m)
    (hb : F t i j = true) (ha : updateStale d (rounds F d ++ roundProbe t i j)) :
    ¬ ofTrace (rounds F d ++ roundProbe t i j) ⊨ .cc := by
  let l := rounds F d
  let H := ofTrace (l ++ roundProbe t i j)
  let a : TxnId := ⟨i.val, t.val⟩
  let b : TxnId := ⟨i.val, t.val+1⟩
  let c : TxnId := ⟨m+j.val, t.val+1⟩
  have ha' : a ∈ ofTrace l := rounds_mem.mpr ⟨by dsimp [a]; omega, by dsimp [a]; omega⟩
  have hb' : b ∈ ofTrace l := rounds_mem.mpr ⟨by dsimp [b]; omega, by dsimp [b]; omega⟩
  have hc' : c ∈ ofTrace l := rounds_mem.mpr ⟨by dsimp [c]; omega, by dsimp [c]; omega⟩
  have hl : ofTrace l ≤ H := ofTrace_le_of_prefix (List.prefix_append _ _)
  have hd : H.Differentiated := ha.1.1.1
  have hbc : H.toAbs.wrK i.val b c := by
    apply mem_toAbs_reads.mpr
    rw [txn_of_le hl hc', rounds_txn hc']
    refine ⟨t.val+1, round_reads.mpr (.inr ⟨?_, rfl⟩),
      writer?_of_le hl hd (rounds_writer.mpr ⟨hb', rfl, rfl⟩)⟩
    exact (selected_bit F t i j).trans hb
  obtain ⟨u, w, hu, ht, hw⟩ := exists_so_of_sublist
    (List.sublist_append_right l (roundProbe t i j)) rfl
  have hcu : H.toAbs.wrK (m+j.val) c u := by
    apply mem_toAbs_reads.mpr
    rw [ht]
    exact ⟨t.val+1, List.mem_cons_self, writer?_of_le hl hd (rounds_writer.mpr ⟨hc', rfl, rfl⟩)⟩
  have haw : H.toAbs.wrK i.val a w := by
    apply mem_toAbs_reads.mpr
    rw [hw]
    exact ⟨t.val, List.mem_cons_self, writer?_of_le hl hd (rounds_writer.mpr ⟨ha', rfl, rfl⟩)⟩
  obtain ⟨p, hp⟩ := List.getElem?_of_mem haw
  have hbw : TransGen H.toAbs.rel b w :=
    .tail (.tail (.single (.inr hbc.wr)) (.inr hcu.wr)) (.inl hu)
  have hne : b ≠ a := fun e => Nat.succ_ne_self t.val (congrArg TxnId.idx e)
  rintro ⟨co, hco⟩
  have := hco.strictTotal
  have hba := hco.ax _ p i.val a b hp hne (toAbs_writes_of_wrK hbc) hbw
  have hab : co a b :=
    hco.rel_le _ _ (.inl ⟨rfl, Nat.lt_succ_self _, mem_of_le hl hb'⟩)
  exact Std.Irrefl.irrefl (r := co) _ (IsTrans.trans _ _ _ hab hba)

/-- The two reads preserve membership in `updateStale d`. At every level from CC
to SER the extension satisfies the level exactly when the selected bit is false.
The probe uses session `2 * m`, outside the prefix limit when `S = 2 * m`. -/
theorem roundProbe_iff (hi : Level.cc ≤ I) (F : Choices d m) (t : Fin (d - 1)) (i j : Fin m) :
    updateStale d (rounds F d ++ roundProbe t i j) ∧
    (ofTrace (rounds F d ++ roundProbe t i j) ⊨ I ↔ F t i j = false) := by
  obtain ⟨ha, hs⟩ := probe_ser F t i j
  refine ⟨ha, fun h => Bool.eq_false_iff.mpr fun hb => ?_, fun hb => (hs hb).mono (Level.le_ser I)⟩
  exact probe_not_cc F t i j hb ha (h.mono hi)

/-- For each level from CC to SER, two different choices give distinguishable
inputs on `updateStale d`. -/
theorem distinguishable_rounds (hi : Level.cc ≤ I) {G : Choices d m} (hne : F ≠ G) :
    Distinguishable I (updateStale d) (rounds F d) (rounds G d) := by
  by_contra hn
  apply hne
  funext t i j
  obtain ⟨hf, hf'⟩ := roundProbe_iff hi F t i j
  obtain ⟨hg, hg'⟩ := roundProbe_iff hi G t i j
  have he : F t i j = false ↔ G t i j = false := hf'.symm.trans
    ((not_not.mp (fun h => hn ⟨_, hf, hg, h⟩)).trans hg')
  cases h₁ : F t i j <;> cases h₂ : G t i j <;> simp_all

/-- Assume `2 * m ≤ K`, `2 * m ≤ S` and `d ≤ V`. The lower bound on `SI.Within d K V S`
is `(d - 1) * m ^ 2` bits at each level from CC to SER.
The checker must be correct at that level on all of `updateStale d`. -/
theorem needsBits_rounds (hi : Level.cc ≤ I) (d m K V S : ℕ)
    (hk : 2*m ≤ K) (hs : 2*m ≤ S) (hv : d ≤ V) :
    NeedsBits I (updateStale d) (SI.Within d K V S) ((d - 1) * m ^ 2) := by
  refine NeedsBits.of_distinguishable_card (fun F : Choices d m => rounds F d)
    (fun F => within_rounds F hk hs hv) (fun _ _ h => distinguishable_rounds hi h) ?_
  simp [Choices, ← Nat.pow_mul, pow_two, Nat.mul_comm (m*m)]

/-- For `K ≤ S` and `d ≤ V`, use two groups of `K / 2` keys on `SI.Within d K V S`.
Each comparison checker must be correct on `updateStale d` at a level from CC to SER. -/
theorem needsBits_paths_of_le (hi : Level.cc ≤ I) (d K V S : ℕ) (hs : K ≤ S) (hv : d ≤ V) :
    NeedsBits I (updateStale d) (SI.Within d K V S) ((d - 1) * (K / 2) ^ 2) :=
  needsBits_rounds hi d (K / 2) K V S (by omega) (by omega) hv

/-- For `K ≤ S` and `d ≤ V`, the path bound on `SI.Within d K V S` applies to
each SER checker correct on all of `updateStale d`. -/
theorem needsBits_paths (d K V S : ℕ) (hs : K ≤ S) (hv : d ≤ V) :
    NeedsBits .ser (updateStale d) (SI.Within d K V S) ((d - 1) * (K / 2) ^ 2) :=
  needsBits_paths_of_le (Level.le_ser .cc) d K V S hs hv

end IsolationMonitoring.Optimal.SER.Window
