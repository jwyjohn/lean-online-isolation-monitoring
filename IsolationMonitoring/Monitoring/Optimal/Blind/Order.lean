module

public import IsolationMonitoring.Monitoring.Optimal.CC.ManyProbes
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFutures
public import IsolationMonitoring.Monitoring.Staleness.Serial
public import IsolationMonitoring.Isolation.Hierarchy

/-!
# Facts about SI commit orders

`no_middle` rules out a writer between a read source and the reader when the
intermediate writer uses the read key. `forced` places one transaction in each
gap between two ordered transactions when adjacent placements cannot both meet
the required predicate.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind

open History

variable {n k : ℕ}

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

private abbrev R (i : ℕ) : TxnId := ⟨0,i⟩
private abbrev P (i : ℕ) : TxnId := ⟨1,i⟩

/-- In an SI order, take indices `cut i` of session 0 and the first `n` transactions
of session 1. The first hypothesis places the first transaction after `cut 0`
when `n` is positive. The second places the last transaction before `cut n`.
Suppose that placing transaction `j` between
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
    exact (show P i ≠ A (i+1) by simp [P,A,R])
      (Std.Trichotomous.trichotomous _ _ hn he)
  have h := move (i+1) i (n-(i+1)) (by omega) (by omega) he
  rw [show i+1+(n-(i+1)) = n by omega] at h
  exact last _ (by omega) h

end IsolationMonitoring.Optimal.Blind
