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

/-- `co` is a commit order of `H` for SI.
Each transaction `⟨session,j+shift⟩` with `j < n` belongs to `H`.
No `A i` equals one of these transactions.
The hypothesis `first` is `0 < n → co (A 0) ⟨session,shift⟩`.
The hypothesis `last` is `j+1 = n → ¬ co (A n) ⟨session,j+shift⟩`.
The hypothesis `gap` is `co (A i) ⟨session,j+shift⟩ →
co ⟨session,j+shift⟩ (A (i+1)) → Q i j` for `i,j < n`.
The hypothesis `apart` is `Q i j → ¬ Q i (j+1)` when `j+1 < n`.
Then `Q i i` holds for every `i < n`. -/
theorem forced_shifted {H : History ℕ ℕ} {co : TxnId → TxnId → Prop}
    {Q : ℕ → ℕ → Prop} (A : ℕ → TxnId) (session shift : ℕ)
    (hc : IsCommitOrder .si H.toAbs co)
    (hp : ∀ j < n, (⟨session,j+shift⟩ : TxnId) ∈ H)
    (hneq : ∀ i j, A i ≠ (⟨session,j+shift⟩ : TxnId))
    (first : 0 < n → co (A 0) ⟨session,shift⟩)
    (last : ∀ j, j+1 = n → ¬ co (A n) ⟨session,j+shift⟩)
    (gap : ∀ i < n, ∀ j < n, co (A i) ⟨session,j+shift⟩ →
      co ⟨session,j+shift⟩ (A (i+1)) → Q i j)
    (apart : ∀ i < n, ∀ j, j+1 < n → Q i j → ¬ Q i (j+1)) :
    ∀ i < n, Q i i := by
  have := hc.strictTotal
  let P' (j : ℕ) : TxnId := ⟨session,j+shift⟩
  have advance (i j : ℕ) (hi : i < n) (hj : j+1 < n)
      (h : co (A i) (P' j)) : co (A (i+1)) (P' (j+1)) := by
    have he : co (P' j) (P' (j+1)) := by
      exact hc.rel_le _ _ (.inl ⟨rfl, by simp [P'], hp _ (by omega)⟩)
    by_contra hn
    have hb : co (P' (j+1)) (A (i+1)) := by
      by_contra h'
      exact (hneq _ _) (Std.Trichotomous.trichotomous (P' (j+1)) (A (i+1)) h' hn).symm
    exact apart i hi j hj (gap i hi j (by omega) h (IsTrans.trans _ _ _ he hb))
      (gap i hi _ hj (IsTrans.trans _ _ _ h he) hb)
  have move (a b p : ℕ) (ha : a+p ≤ n) (hb : b+p < n) (h : co (A a) (P' b)) :
      co (A (a+p)) (P' (b+p)) := by
    induction p with
    | zero => exact h
    | succ p ih =>
      exact advance (a+p) (b+p) (by omega) hb (ih (by omega) (by omega))
  intro i hi
  have lo : co (A i) (P' i) := by
    simpa [P'] using move 0 0 i (by omega) (by omega) (by simpa [P'] using first (by omega))
  apply gap i hi i hi lo
  by_contra hn
  have he : co (A (i+1)) (P' i) := by
    by_contra he
    exact (hneq _ _) (Std.Trichotomous.trichotomous (P' i) (A (i+1)) hn he).symm
  have h := move (i+1) i (n-(i+1)) (by omega) (by omega) he
  have hindex : i + (n-(i+1)) = n-1 := by omega
  rw [show i+1+(n-(i+1)) = n by omega, hindex] at h
  exact last (n-1) (by omega) (by simpa [P'] using h)

/-- For `n : ℕ`, `H : History ℕ ℕ`, `co : TxnId → TxnId → Prop`,
`Q : ℕ → ℕ → Prop` and `cut : ℕ → ℕ`, assume `IsCommitOrder .si H.toAbs co`.
Assume `∀ j < n, (⟨1,j⟩ : TxnId) ∈ H`.
Assume `0 < n → co ⟨0,cut 0⟩ ⟨1,0⟩`.
Assume `∀ j, j+1 = n → ¬ co ⟨0,cut n⟩ ⟨1,j⟩`.
Assume `∀ i < n, ∀ j < n, co ⟨0,cut i⟩ ⟨1,j⟩ →
  co ⟨1,j⟩ ⟨0,cut (i+1)⟩ → Q i j`.
Assume `∀ i < n, ∀ j, j+1 < n → Q i j → ¬ Q i (j+1)`.
Then `∀ i < n, Q i i`. -/
theorem forced {H : History ℕ ℕ} {co : TxnId → TxnId → Prop} {Q : ℕ → ℕ → Prop}
    (cut : ℕ → ℕ) (hc : IsCommitOrder .si H.toAbs co)
    (hp : ∀ j < n, (⟨1,j⟩ : TxnId) ∈ H)
    (first : 0 < n → co ⟨0,cut 0⟩ ⟨1,0⟩)
    (last : ∀ j, j+1 = n → ¬ co ⟨0,cut n⟩ ⟨1,j⟩)
    (gap : ∀ i < n, ∀ j < n, co ⟨0,cut i⟩ ⟨1,j⟩ →
      co ⟨1,j⟩ ⟨0,cut (i+1)⟩ → Q i j)
    (apart : ∀ i < n, ∀ j, j+1 < n → Q i j → ¬ Q i (j+1)) :
    ∀ i < n, Q i i := by
  exact forced_shifted (fun i => R (cut i)) 1 0 hc hp
    (by intro i j; simp [R]) first last gap apart

end IsolationMonitoring.Optimal.Blind
