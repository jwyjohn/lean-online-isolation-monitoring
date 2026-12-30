module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountRounds
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontExactProbes

/-!
# A lower bound from paths between SI writers

Each edge in the SI graph of `rounds` either goes to a later round or records a read
from the first group of keys to the second group in one round. Two such reads cannot
give a path of length two in the same round. Thus each choice gives a separate path test.

The lower bound applies to each checker correct for SI on all inputs with no blind
overwrite and staleness at most `d`. It counts the bits of an injective code for the
states reached on `SI.Within d K V S`. With `K ≤ S` and `d ≤ V`, the family gives
`(d - 1) * (K / 2) ^ 2` bits.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Relation Staleness OnlineChecker

variable {d m K V S k v : ℕ} {F : Choices d m} {x y z : TxnId}

/-- In the round family, `x` writes version `(k, v)` exactly when it occurs
in the history with session index `k` and transaction index `v`. -/
theorem rounds_writer :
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
  · rintro ⟨rfl,rfl⟩
    exact round_last

/-- A read from `x` uses the key with index `x.sid`. The reader is the next
transaction in that session or selects this key in the same round. -/
theorem rounds_wr (h : (ofTrace (rounds F d)).toAbs.wrK k x y) :
    k = x.sid ∧ ((x.sid = y.sid ∧ y.idx = x.idx + 1) ∨
      (selected F y.sid y.idx x.sid = true ∧ x.idx = y.idx)) := by
  have hy : y ∈ ofTrace (rounds F d) := (mem_of_rel (Or.inr h.wr)).2
  obtain ⟨v, hv, hw⟩ := mem_toAbs_reads.mp h
  obtain ⟨_, hk, he⟩ := rounds_writer.mp hw
  rw [rounds_txn hy, hk, he] at hv
  exact ⟨hk, round_reads.mp hv⟩

/-- A child on key `k` belongs to session `k` and writes in the next round. -/
theorem rounds_child (h : (ofTrace (rounds F d)).toAbs.Child k x y) :
    k = y.sid ∧ y.idx = x.idx + 1 := by
  have hw := h.writes
  rw [toAbs_writes_iff, rounds_txn (mem_of_toAbs_writes h.writes)] at hw
  have hk := round_writes.mp hw
  obtain ⟨he, ⟨_, hr⟩ | ⟨hs, _⟩⟩ := rounds_wr h.wrK
  · exact ⟨hk, hr⟩
  · have := selected_bounds hs
    omega

private theorem rounds_anti (h : (ofTrace (rounds F d)).toAbs.anti y z) :
    y.idx < z.idx := by
  obtain ⟨k, x, hw, hc, hne⟩ := h
  obtain ⟨hk, hz⟩ := rounds_child hc
  obtain ⟨he, ⟨hs, hr⟩ | ⟨_, hr⟩⟩ := rounds_wr hw
  · exact (hne (congrArg₂ TxnId.mk (hk.symm.trans (he.trans hs)) (hz.trans hr.symm))).elim
  · omega

/-- A strict increase of the round, or one selected read within a round. -/
private def RoundOrder (F : Choices d m) (x y : TxnId) : Prop :=
  x.idx < y.idx ∨ (x.idx = y.idx ∧ selected F y.sid y.idx x.sid = true)

private theorem rounds_rel (h : (ofTrace (rounds F d)).toAbs.rel x y) :
    RoundOrder F x y := by
  rcases h with hs | hw
  · exact Or.inl hs.2.1
  obtain ⟨k, hk⟩ := AbsHistory.wr_iff.mp hw
  rcases (rounds_wr hk).2 with ⟨_, hr⟩ | ⟨hs, hr⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨hr, hs⟩

private theorem rounds_edge (h : graph (rounds F d) x y) : RoundOrder F x y := by
  rcases h with he | ⟨b, hr, ha⟩
  · exact rounds_rel he
  · have hb := rounds_anti ha
    rcases rounds_rel hr with h | ⟨h, _⟩ <;> exact Or.inl (by omega)

private theorem rounds_path (p : TransGen (graph (rounds F d)) x y) : RoundOrder F x y := by
  induction p with
  | single h => exact rounds_edge h
  | tail _ h ih =>
    rcases ih with hu | ⟨hu, hs⟩ <;> rcases rounds_edge h with hv | ⟨hv, ht⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · have := selected_bounds hs
      have := selected_bounds ht
      omega

/-- Each matrix of reads gives a history that satisfies SI. -/
theorem sat_rounds (F : Choices d m) : ofTrace (rounds F d) ⊨ .si := by
  apply (noBlind_rounds F d).sat_si_iff.mpr
  constructor
  · intro k a b c hb hc
    obtain ⟨hs, hi⟩ := rounds_child hb
    obtain ⟨ht, hj⟩ := rounds_child hc
    exact congrArg₂ TxnId.mk (hs.symm.trans ht) (hi.trans hj.symm)
  · refine ⟨fun x hp => ?_⟩
    rcases rounds_path hp with h | ⟨_, hs⟩
    · exact Nat.lt_irrefl _ h
    · have := selected_bounds hs
      omega

private theorem path_bit (F : Choices d m) (t : Fin (d - 1)) (i j : Fin m) :
    ReflTransGen (graph (rounds F d)) ⟨i.val, t.val+1⟩ ⟨m+j.val, t.val+1⟩ ↔
      F t i j = true := by
  rw [← selected_bit F t i j]
  constructor
  · intro h
    rcases reflTransGen_iff_eq_or_transGen.mp h with he | hp
    · simp only [TxnId.mk.injEq] at he
      omega
    · rcases rounds_path hp with h | ⟨_, h⟩
      · exact (Nat.lt_irrefl _ h).elim
      · exact h
  · intro he
    have hx : (⟨i.val, t.val+1⟩ : TxnId) ∈ ofTrace (rounds F d) :=
      rounds_mem.mpr ⟨show i.val < 2*m by omega, show t.val+1 < d by omega⟩
    have hy : (⟨m+j.val, t.val+1⟩ : TxnId) ∈ ofTrace (rounds F d) :=
      rounds_mem.mpr ⟨show m+j.val < 2*m by omega, show t.val+1 < d by omega⟩
    refine .single (Or.inl (Or.inr (AbsHistory.wr_iff.mpr ⟨i.val, ?_⟩)))
    apply mem_toAbs_reads.mpr
    rw [rounds_txn hy]
    exact ⟨t.val+1, round_reads.mpr (Or.inr ⟨he, rfl⟩), rounds_writer.mpr ⟨hx, rfl, rfl⟩⟩

private theorem rounds_version (hx : x ∈ ofTrace (rounds F d)) :
    ∃ i, ((versions (rounds F d) x.sid).take d)[i]? = some x.idx ∧
      Writer (rounds F d) x.sid i x := by
  have hd := (noBlind_rounds F d).1.1
  have hw := rounds_writer.mpr ⟨hx, rfl, rfl⟩
  have hm : x.idx ∈ versions (rounds F d) x.sid :=
    mem_versions.mpr (writer?_ofTrace_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨x, hw⟩))
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
  rw [List.take_of_length_le (length_versions_le hd (names_rounds F) _)]
  exact ⟨i, hi, x.idx, hi, hw⟩

private theorem round_successor (F : Choices d m) (t : Fin (d - 1)) (i : Fin m) :
    (ofTrace (rounds F d)).toAbs.Child i.val ⟨i.val,t.val⟩ ⟨i.val,t.val+1⟩ := by
  have hx : (⟨i.val,t.val⟩ : TxnId) ∈ ofTrace (rounds F d) :=
    rounds_mem.mpr ⟨show i.val < 2*m by omega, show t.val < d by omega⟩
  have hy : (⟨i.val,t.val+1⟩ : TxnId) ∈ ofTrace (rounds F d) :=
    rounds_mem.mpr ⟨show i.val < 2*m by omega, show t.val+1 < d by omega⟩
  refine ⟨mem_toAbs_reads.mpr ?_, ?_⟩
  · rw [rounds_txn hy]
    exact ⟨t.val, round_reads.mpr (Or.inl ⟨rfl, rfl⟩), rounds_writer.mpr ⟨hx, rfl, rfl⟩⟩
  · rw [toAbs_writes_iff, rounds_txn hy]
    exact round_writes.mpr rfl

/-- In session `2 * m`, read version `t.val + 1` of the key in the second group.
Then read version `t.val` of the key in the first group.
This session lies outside the prefix limit when `S = 2 * m`. -/
def roundProbe (t : Fin (d - 1)) (i j : Fin m) : List (Arrival ℕ ℕ) :=
  [readProbe (2*m) (m+j.val) (t.val+1), readProbe (2*m) i.val t.val]

/-- The probe is admissible after every input of the family. SI holds on the
extension exactly when the selected bit is false. -/
theorem roundProbe_iff (F : Choices d m) (t : Fin (d - 1)) (i j : Fin m) :
    Admissible.updateStale d (rounds F d ++ roundProbe t i j) ∧
    (ofTrace (rounds F d ++ roundProbe t i j) ⊨ .si ↔ F t i j = false) := by
  have hl := (within_rounds F le_rfl le_rfl le_rfl).1
  have h := run_spec hl.1 hl.2
  cases he : (checker ℕ ℕ d).run (rounds F d) with
  | none =>
    rw [he] at h
    exact (h (sat_rounds F)).elim
  | some σ =>
    rw [he] at h
    change Inv d (rounds F d) σ at h
    have hs : ∀ c ∈ rounds F d, c.sid ≠ 2*m := fun c hc => ((names_rounds F c hc).1).ne
    have hx : (⟨i.val,t.val⟩ : TxnId) ∈ ofTrace (rounds F d) :=
      rounds_mem.mpr ⟨show i.val < 2*m by omega, show t.val < d by omega⟩
    have hy : (⟨m+j.val,t.val+1⟩ : TxnId) ∈ ofTrace (rounds F d) :=
      rounds_mem.mpr ⟨show m+j.val < 2*m by omega, show t.val+1 < d by omega⟩
    obtain ⟨a, ha, hw⟩ := rounds_version hx
    obtain ⟨b, hb, ht⟩ := rounds_version hy
    obtain ⟨q, rfl, hq⟩ := (h.chains hw).mp (round_successor F t i)
    obtain ⟨had, test⟩ := h.read_version hl hs hb ha
    refine ⟨had, test.trans ?_⟩
    have hr : (Role.version (m+j.val) b).valid d = true := decide_eq_true (get_version hb).1
    rw [h.covers hq (List.getElem?_eq_some_iff.mp ha).1 hr]
    have path : Reach (graph (rounds F d)) ⟨i.val,t.val+1⟩
        (Group (rounds F d) (.version (m+j.val) b)) ↔ F t i j = true := by
      rw [← path_bit F t i j]
      constructor
      · rintro ⟨z, hp, hz⟩
        exact (Writer.unique hz ht) ▸ hp
      · exact fun hp => ⟨_, hp, ht⟩
    rw [path, Bool.not_eq_true]

/-- Different matrices give distinguishable inputs on the staleness promise. -/
theorem distinguishable_rounds {G : Choices d m} (h : F ≠ G) :
    Distinguishable .si (Admissible.updateStale d) (rounds F d) (rounds G d) := by
  by_contra hn
  apply h
  funext t i j
  obtain ⟨hf, hf'⟩ := roundProbe_iff F t i j
  obtain ⟨hg, hg'⟩ := roundProbe_iff G t i j
  have he : F t i j = false ↔ G t i j = false := hf'.symm.trans
    ((not_not.mp (fun hne => hn ⟨_, hf, hg, hne⟩)).trans hg')
  cases h₁ : F t i j <;> cases h₂ : G t i j <;> simp_all

/-- Assume `2 * m ≤ K`, `2 * m ≤ S` and `d ≤ V`. On `SI.Within d K V S`, each SI
checker correct on all of `Admissible.updateStale d` needs at least `(d - 1) * m ^ 2` bits.
Each round after initialization contributes one bit per pair of keys from different groups. -/
theorem needsBits_rounds (d m K V S : ℕ) (hk : 2*m ≤ K) (hs : 2*m ≤ S) (hv : d ≤ V) :
    NeedsBits .si (Admissible.updateStale d) (SI.Within d K V S) ((d - 1) * m ^ 2) := by
  intro C hc b hb
  apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
  have h := hc.card_le_two_pow_of_distinguishable (fun F : Choices d m => rounds F d)
    (fun F => within_rounds F hk hs hv) (fun _ _ he => distinguishable_rounds he) hb
  simpa [Choices, ← Nat.pow_mul, pow_two, Nat.mul_comm (m*m)] using h

/-- For `K ≤ S` and `d ≤ V`, use two groups of `K / 2` keys. The path bound on
`SI.Within d K V S` applies to each SI checker correct on all of `Admissible.updateStale d`. -/
theorem needsBits_paths (d K V S : ℕ) (hs : K ≤ S) (hv : d ≤ V) :
    NeedsBits .si (Admissible.updateStale d) (SI.Within d K V S)
      ((d - 1) * (K / 2) ^ 2) :=
  needsBits_rounds d (K / 2) K V S (by omega) (by omega) hv

end IsolationMonitoring.SI.Front
