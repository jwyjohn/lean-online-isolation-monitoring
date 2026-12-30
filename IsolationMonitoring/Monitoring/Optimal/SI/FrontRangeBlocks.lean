module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangePaths
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontCountRounds
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A lower bound from blocks of keys with shared sessions

Use the same `2*m` sessions for each of `B` blocks of `2*m` keys. A block has
`d` rounds. As in `rounds`, a writer in the second group selects versions from
the first group in the same round. All edges between blocks go to later rounds.
Thus each selection still gives an independent path test. The probes use session
`2*m`. The inputs use sessions with numbers below `2*m`.

`needsBits_blocks` counts bits on `SI.Within d K V S` for each checker correct for
SI on all inputs of `Admissible.updateStale d`.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Relation OnlineChecker

variable {d B m K V S : ℕ}

/-- Each block has its own matrix of choices for each round after initialization. -/
abbrev Blocks (d B m : ℕ) := Fin B → Choices d m

/-- The choices of one block. Use empty selections after the last block. -/
def matrix (F : Blocks d B m) (b : ℕ) : Choices d m :=
  if h : b < B then F ⟨b,h⟩ else fun _ _ _ => false

/-- The session is the key number within the block. Extra reads use the version
of the current round in the same block. -/
def blockSchedule (F : Blocks d B m) : Schedule d (B*(2*m)) (2*m) (B*d) where
  count _ := d
  pos k v := ⟨k%(2*m),v+d*(k/(2*m))⟩
  extra t k v := decide (t.idx = v+d*(k/(2*m))) &&
    selected (matrix F (k/(2*m))) t.sid v (k%(2*m))

/-- Every block schedule assigns its reads and writes in the required order. -/
theorem block_valid (F : Blocks d B m) : (blockSchedule F).Valid := by
  refine ⟨fun _ => le_rfl, ?_, ?_, ?_⟩
  · intro k v hk hv
    have hm : 0 < 2*m := Nat.pos_of_ne_zero (by intro he; simp [he] at hk)
    have hb := (Nat.div_lt_iff_lt_mul hm).mpr hk
    have ht := Nat.mul_le_mul_left d hb
    rw [Nat.mul_succ,Nat.mul_comm d B] at ht
    change v < d at hv
    exact ⟨Nat.mod_lt k hm,show v+d*(k/(2*m)) < B*d by omega⟩
  · intro k v w _ hv _
    exact ⟨rfl,Nat.add_lt_add_right hv _⟩
  · intro t k v _ _ he
    simp only [blockSchedule,Bool.and_eq_true,decide_eq_true_eq] at he
    have := selected_bounds he.2
    simp only [blockSchedule,Schedule.Precedes]
    omega

private theorem coords {i n : ℕ} (hi : i < n) (b : ℕ) :
    (i+n*b)%n = i ∧ (i+n*b)/n = b := by
  have h := finProdFinEquiv.symm_apply_apply (Fin.last b, (⟨i,hi⟩ : Fin n))
  exact ⟨congrArg (fun p => p.2.val) h, congrArg (fun p => p.1.val) h⟩

/-- A coordinate in block `b` has index below the total size of all `B` blocks. -/
theorem coord_lt {i n : ℕ} (hi : i < n) (b : Fin B) : i+n*b.val < B*n :=
  (finProdFinEquiv (b, (⟨i,hi⟩ : Fin n))).isLt

/-- A choice at the common round of two transactions. -/
private def chosen (F : Blocks d B m) (x y : TxnId) : Prop :=
  selected (matrix F (x.idx/d)) y.sid (x.idx%d) x.sid = true

variable {R : TxnId → TxnId → Prop}

private theorem block_path (F : Blocks d B m) {x y : TxnId}
    (classify : ∀ {a b}, R a b → (blockSchedule F).Edge a b) (h : TransGen R x y) :
    x.idx < y.idx ∨ (x.idx = y.idx ∧ chosen F x y) := by
  have edge {x y} (he : R x y) :
      x.idx < y.idx ∨ (x.idx = y.idx ∧ chosen F x y) := by
    rcases classify he with hh | ⟨ht,_,k,v,_,hv,rfl,hr⟩
    · exact Or.inl hh
    · obtain ⟨h₁,h₂⟩ := coords (show v < d from hv) (k/(2*m))
      refine Or.inr ⟨ht,?_⟩
      simp only [chosen,blockSchedule,h₁,h₂]
      exact (Bool.and_eq_true _ _).mp hr |>.2
  induction h with
  | single he => exact edge he
  | tail _ he ih =>
    rcases ih with ht | ⟨ht,ha⟩ <;> rcases edge he with hu | ⟨hu,hb⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · have := selected_bounds ha
      have := selected_bounds hb
      omega

/-- In a graph with the direct dependencies and the schedule edge condition,
the path between the two writers in a block tests the selected bit. -/
theorem block_bit (F : Blocks d B m)
    (step : ∀ {x y}, (ofTrace (blockSchedule F).trace).toAbs.rel x y → R x y)
    (classify : ∀ {x y}, R x y → (blockSchedule F).Edge x y)
    (b : Fin B) (v : Fin (d-1)) (i j : Fin m) :
    let A := blockSchedule F
    ReflTransGen R (A.pos (i.val+2*m*b.val) (v.val+1))
      (A.pos (m+j.val+2*m*b.val) (v.val+1)) ↔ F b v i j = true := by
  let A := blockSchedule F
  let k := i.val+2*m*b.val
  let u := m+j.val+2*m*b.val
  let r := v.val+1
  have hi : i.val < 2*m := by omega
  have hj : m+j.val < 2*m := by omega
  have hr : r < d := by unfold r; omega
  have h₁ := coords hi b.val
  have h₂ := coords hj b.val
  have h₃ := coords hr b.val
  have hm : matrix F b.val = F b := by simp [matrix]
  have eq : chosen F (A.pos k r) (A.pos u r) ↔ F b v i j = true := by
    simp only [chosen,A,blockSchedule,k,u,h₁.1,h₁.2,h₂.1,h₃.1,h₃.2,hm,r,selected_bit]
  change ReflTransGen R (A.pos k r) (A.pos u r) ↔ _
  constructor
  · intro hp
    rcases reflTransGen_iff_eq_or_transGen.mp hp with he | hp
    · have := congrArg TxnId.sid he
      simp only [A,blockSchedule,k,u,h₁.1,h₂.1] at this
      omega
    · rcases block_path F classify hp with h | ⟨_,h⟩
      · simp only [A,blockSchedule,k,u,h₁.2,h₂.2,lt_self_iff_false] at h
      · exact eq.mp h
  · intro he
    have hy : A.pos u r ∈ ofTrace A.trace := Schedule.mem.mpr
      ((block_valid F).bounds (k := u) (v := r) (coord_lt hj b) hr)
    refine .single (step (Or.inr (AbsHistory.wr_iff.mpr ⟨k,(block_valid F).wr.mpr
      ⟨hy,coord_lt hi b,r,hr,rfl,Or.inr ?_⟩⟩)))
    simp [A,blockSchedule,k,u,h₁.1,h₁.2,h₂.1,h₂.2,hm,r,selected_bit,he]

/-- For different choices, two reads in session `2*m` separate the inputs for SI
on `Admissible.updateStale d`. -/
theorem distinguishable_blocks {F G : Blocks d B m} (hne : F ≠ G) :
    Distinguishable .si (Admissible.updateStale d) (blockSchedule F).trace
      (blockSchedule G).trace := by
  by_contra hn
  apply hne
  funext b v i j
  have hv : v.val+1 < d := by omega
  have he := (block_valid F).agree (block_valid G) hn (v := v.val) (b := v.val+1)
    (coord_lt (show i.val < 2*m by omega) b) hv hv
    (coord_lt (show m+j.val < 2*m by omega) b) hv hv
  have bit (A : Blocks d B m) := block_bit A (R := graph (blockSchedule A).trace)
    Or.inl (block_valid A).edge b v i j
  exact Bool.eq_iff_iff.mpr ((bit F).symm.trans (he.trans (bit G)))

/-- If level `I` separates the block schedules, one bit per choice is necessary
on `SI.Within d K V S` for checkers correct for `I` on `updateStale d`. -/
theorem needsBits_blocks_of {I : Level} (hk : B*(2*m) ≤ K) (hs : 2*m ≤ S) (hv : d ≤ V)
    (sep : ∀ {F G : Blocks d B m}, F ≠ G → Distinguishable I (Admissible.updateStale d)
      (blockSchedule F).trace (blockSchedule G).trace) :
    NeedsBits I (Admissible.updateStale d) (SI.Within d K V S) (B*(d-1)*m^2) := by
  apply NeedsBits.of_distinguishable_card (fun F : Blocks d B m => (blockSchedule F).trace)
  · exact fun F => ⟨(block_valid F).within.1,(blockSchedule F).names.mono hs hk hv⟩
  · exact fun _ _ => sep
  · simp only [Blocks,Choices,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← Nat.pow_mul]
    exact le_of_eq (congrArg (fun x => 2^x) (by ring))

/-- With `B` blocks of `2*m` keys, `2*m` sessions and `d` values available, each checker
correct for SI on `Admissible.updateStale d` needs at least one bit per choice of
block, update round and ordered pair across the two groups on `SI.Within d K V S`. -/
theorem needsBits_blocks (d B m K V S : ℕ) (hk : B*(2*m) ≤ K) (hs : 2*m ≤ S) (hv : d ≤ V) :
    NeedsBits .si (Admissible.updateStale d) (SI.Within d K V S)
      (B*(d-1)*m^2) :=
  needsBits_blocks_of hk hs hv distinguishable_blocks

end IsolationMonitoring.SI.Front
