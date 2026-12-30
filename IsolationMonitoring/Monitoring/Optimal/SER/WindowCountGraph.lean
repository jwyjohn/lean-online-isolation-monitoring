module

public import IsolationMonitoring.Monitoring.Optimal.SER.WindowCountTrace
public import IsolationMonitoring.Monitoring.Optimal.SER.GraphForm
public import IsolationMonitoring.Monitoring.Optimal.SI.GraphForm

/-!
# SER on the input and SI on the expanded input

For an input in `Admissible.updateStale d`, `sat_expand_iff` equates the two verdicts.
An anti-dependency in the SER graph starts at a reader. In the absence of a fork,
this reader does not write the key. Its second transaction reads the key again.
The session edge to that transaction and the anti-dependency from it give an SI edge.
The theorem `path_expand_iff` gives the corresponding paths in both graphs.

In the opposite direction each edge of the expanded SER graph projects to an original
edge or goes from the first transaction of a pair to the second. Hence the expansion
also preserves SER.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SER.Window

open History Admissible Relation

variable {l : List (Arrival ℕ ℕ)} {d k v : ℕ} {x y : TxnId}

private theorem write_base (h : (ofTrace (expand l)).toAbs.Writes x k) :
    x = first (base x) ∧ (ofTrace l).toAbs.Writes (base x) k := by
  rw [toAbs_writes_iff] at h
  rcases cases_pair x with he | he
  · rw [he, txn_first] at h
    exact ⟨he, h⟩
  · rw [he, txn_second] at h
    exact (repeat_no_write _ _ h).elim

private theorem read_base (h : (k,v) ∈ ((ofTrace (expand l)).txn x).extReads) :
    (k,v) ∈ ((ofTrace l).txn (base x)).extReads ∧
      ((ofTrace l).toAbs.Writes (base x) k → x = first (base x)) := by
  rcases cases_pair x with he | he
  · rw [he, txn_first] at h
    exact ⟨h, fun _ => he⟩
  · rw [he, txn_second, repeat_mem] at h
    exact ⟨h.1, fun hw => (h.2 hw).elim⟩

private theorem wr_base (hl : updateStale d l)
    (h : (ofTrace (expand l)).toAbs.wrK k x y) :
    (ofTrace l).toAbs.wrK k (base x) (base y) ∧
      ((ofTrace l).toAbs.Writes (base y) k → y = first (base y)) := by
  have he := (write_base (toAbs_writes_of_wrK h)).1
  obtain ⟨v, hr, hw⟩ := mem_toAbs_reads.mp h
  obtain ⟨ht, hy⟩ := read_base hr
  have hv := lastWrite_of_writer? hw
  rw [he, txn_first] at hv
  exact ⟨mem_toAbs_reads.mpr ⟨v, ht, (writer?_eq_some_iff hl.1.1.1).mpr
    ⟨mem_base (mem_of_writer? hw), hv⟩⟩, hy⟩

private theorem edge_base (hl : updateStale d l)
    (h : (ofTrace (expand l)).toAbs.serGraph x y) :
    (ofTrace l).toAbs.serGraph (base x) (base y) ∨ base x = base y ∧ x.idx < y.idx := by
  rcases h with (hs | hw) | ⟨k, u, hr, hc, hn⟩
  · obtain ⟨he, hi, hy⟩ := hs
    by_cases ht : x.idx / 2 < y.idx / 2
    · exact .inl (.inl (.inl ⟨he, ht, mem_base hy⟩))
    · exact .inr ⟨congrArg₂ TxnId.mk he (by omega : x.idx / 2 = y.idx / 2), hi⟩
  · obtain ⟨k, hk⟩ := AbsHistory.wr_iff.mp hw
    exact .inl (.inl (.inr (wr_base hl hk).1.wr))
  · obtain ⟨hy, hw⟩ := write_base hc.writes
    obtain ⟨hx, hm⟩ := wr_base hl hr
    refine .inl (.inr ⟨k, base u, hx, ⟨(wr_base hl hc.wrK).1, hw⟩, fun e => hn ?_⟩)
    exact hy.trans ((congrArg first e).trans (hm (e ▸ hw)).symm)

private theorem path_base (hl : updateStale d l)
    (h : TransGen (ofTrace (expand l)).toAbs.serGraph x y) :
    TransGen (ofTrace l).toAbs.serGraph (base x) (base y) ∨
      base x = base y ∧ x.idx < y.idx := by
  induction h with
  | single he => exact (edge_base hl he).imp_left TransGen.single
  | tail _ he ih =>
    rcases ih with hp | ⟨hp, hi⟩ <;> rcases edge_base hl he with h | ⟨h, hj⟩
    · exact .inl (hp.tail h)
    · exact .inl (h ▸ hp)
    · exact .inl (.single (hp.symm ▸ h))
    · exact .inr ⟨hp.trans h, hi.trans hj⟩

/-- Repeating the reads after each arrival preserves SER on `updateStale d`. -/
theorem ser_expand (hl : updateStale d l) (hs : ofTrace l ⊨ .ser) :
    ofTrace (expand l) ⊨ .ser := by
  apply (updateStale_expand hl).1.sat_ser_iff.mpr
  refine ⟨fun x hp => ?_⟩
  rcases path_base hl hp with h | ⟨_, h⟩
  · exact (hl.1.sat_ser_iff.mp hs).irrefl _ h
  · exact Nat.lt_irrefl _ h

/-- For an input in `updateStale d`, if `writer?` returns `x` for a version,
it returns `first x` for that version in the expansion. -/
theorem writer_first (hl : updateStale d l)
    (hw : (ofTrace l).writer? k v = some x) :
    (ofTrace (expand l)).writer? k v = some (first x) := by
  rw [writer?_eq_some_iff (updateStale_expand hl).1.1.1, mem_first, txn_first]
  exact ⟨mem_of_writer? hw, lastWrite_of_writer? hw⟩

private theorem wr_first (hl : updateStale d l) (h : (ofTrace l).toAbs.wrK k x y) :
    (ofTrace (expand l)).toAbs.wrK k (first x) (first y) := by
  obtain ⟨v, hr, hw⟩ := mem_toAbs_reads.mp h
  apply mem_toAbs_reads.mpr
  rw [txn_first]
  exact ⟨v, hr, writer_first hl hw⟩

private theorem child_first (hl : updateStale d l) (h : (ofTrace l).toAbs.Child k x y) :
    (ofTrace (expand l)).toAbs.Child k (first x) (first y) := by
  refine ⟨wr_first hl h.wrK, ?_⟩
  rw [toAbs_writes_iff, txn_first]
  exact h.writes

private theorem edge_first (hl : updateStale d l) (hf : (ofTrace l).toAbs.NoFork)
    (h : (ofTrace l).toAbs.serGraph x y) :
    (ofTrace (expand l)).toAbs.siGraph (first x) (first y) := by
  rcases h with (hs | hw) | ⟨k, u, hr, hc, hn⟩
  · exact .inl (.inl ⟨hs.1, Nat.mul_lt_mul_of_pos_left hs.2.1 (by decide),
      mem_first.mpr hs.2.2⟩)
  · obtain ⟨_, hk⟩ := AbsHistory.wr_iff.mp hw
    exact .inl (.inr (wr_first hl hk).wr)
  · have hm := (mem_of_rel (Or.inr hr.wr)).2
    have hno : ¬ (ofTrace l).toAbs.Writes x k := fun hw => hn (hf k u y x hc ⟨hr, hw⟩)
    refine .inr ⟨second x, .inl ⟨rfl, Nat.lt_succ_self _, mem_second.mpr hm⟩,
      k, first u, ?_, child_first hl hc, fun e => hn ?_⟩
    · obtain ⟨v, ht, hw⟩ := mem_toAbs_reads.mp hr
      apply mem_toAbs_reads.mpr
      rw [txn_second]
      exact ⟨v, repeat_mem.mpr ⟨ht, hno⟩, writer_first hl hw⟩
    · simpa using congrArg base e

/-- Assume `updateStale d l` and no fork in the original history. Let `y` be a
transaction in the expansion. The SI graph has a path from `first x` to `y` exactly
when the SER graph has a path from `x` to `base y`. The paths can have length zero. -/
theorem path_expand_iff (hl : updateStale d l) (hf : (ofTrace l).toAbs.NoFork)
    (hy : y ∈ ofTrace (expand l)) :
    ReflTransGen (ofTrace (expand l)).toAbs.siGraph (first x) y ↔
      ReflTransGen (ofTrace l).toAbs.serGraph x (base y) := by
  constructor
  · intro hp
    have hs : ReflTransGen (ofTrace (expand l)).toAbs.serGraph (first x) y :=
      reflTransGen_closed
        (fun _ _ e => (AbsHistory.siGraph_le_transGen_serGraph _ _ e).to_reflTransGen) _ _ hp
    rcases reflTransGen_iff_eq_or_transGen.mp hs with rfl | hs
    · rw [base_first]
    rcases path_base hl hs with h | ⟨he, _⟩
    · simpa using h.to_reflTransGen
    · rw [← he, base_first]
  · intro hp
    have ht : ReflTransGen (ofTrace (expand l)).toAbs.siGraph (first x) (first (base y)) :=
      ReflTransGen.lift (p := (ofTrace (expand l)).toAbs.siGraph) first
        (fun _ _ he => edge_first hl hf he) _ _ hp
    rcases cases_pair y with he | he
    · exact he.symm ▸ ht
    · rw [he] at hy ⊢
      exact ht.tail (.inl (.inl ⟨rfl, Nat.lt_succ_self _, hy⟩))

/-- On `updateStale d`, the SI verdict on the expansion is the SER verdict on the input. -/
theorem sat_expand_iff (hl : updateStale d l) :
    ofTrace (expand l) ⊨ .si ↔ ofTrace l ⊨ .ser := by
  refine ⟨fun hs => ?_, fun hs => (ser_expand hl hs).mono (Level.le_ser .si)⟩
  obtain ⟨hf, ha⟩ := (updateStale_expand hl).1.sat_si_iff.mp hs
  have hf' : (ofTrace l).toAbs.NoFork := by
    intro k u x y hx hy
    simpa using congrArg base (hf k _ _ _ (child_first hl hx) (child_first hl hy))
  apply hl.1.sat_ser_iff.mpr
  refine ⟨fun x hp => ha.irrefl (first x) ?_⟩
  exact TransGen.lift (p := (ofTrace (expand l)).toAbs.siGraph) first
    (fun _ _ he => edge_first hl hf' he) _ _ hp

end IsolationMonitoring.Optimal.SER.Window
