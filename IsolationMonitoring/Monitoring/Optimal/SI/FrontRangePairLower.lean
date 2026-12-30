module

public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeCover
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangePairBits
public import IsolationMonitoring.Monitoring.Optimal.SI.FrontRangeRows

/-!
# A count at depth two for levels from SI to SER

Session zero writes two distinct values at each successive key. All these
inputs satisfy SER. At each later state, a read in that session must give
different verdicts for the two values of each earlier key. A read of the
old value violates SI. A read of the new value preserves SER.

The theorem `pair_card_of_le` applies the count by sets of later states to each
checker correct at its level on all of `Admissible.updateStale 2`. It counts
bits for codes of the states reached on `SI.Within 2 K V S`. The theorem
`pair_card` gives the SI case.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front.Pair

open History Staleness Optimal OnlineChecker Finset

variable {I : Level} {K V S i n x y b R : ℕ} {l w : List (Arrival ℕ ℕ)}

/-- Session zero writes the first value at key `i` and updates it to the second value. -/
def duo (i x y : ℕ) : List (Arrival ℕ ℕ) :=
  [⟨0,⟨[.write i x]⟩⟩,OnlineChecker.Probe.updateProbe 0 i x y]

private theorem extend (hl : SI.Within 1 i V 1 l) {x y : Fin V} (hne : x ≠ y) :
    SI.Within 1 (i+1) V 1 (l ++ duo i x y) ∧
    versions (l ++ duo i x y) i = [y.val,x.val] ∧
    ∀ k < i, versions (l ++ duo i x y) k = versions l k := by
  let a : Arrival ℕ ℕ := ⟨0,⟨[.write i x]⟩⟩
  have hn (c) (hc : c ∈ l) : ¬ c.txn.Writes i := by
    intro h
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (Txn.lastWrite_isSome.mpr h)
    exact (Nat.lt_irrefl i) (hl.2.of_lastWrite hc hv).1
  have ht : versions l i = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨c,hc,he⟩ := mem_versions.mp hv
    exact hn c hc (Txn.writes_of_lastWrite he)
  have he : versions (l ++ [a]) i = [x.val] := by
    simp [versions_concat,ht,a,Txn.lastWrite,Txn.bufAux]
  have ha : Admissible.updateStale 1 (l ++ [a]) :=
    ⟨LowerBound.append_first hl.1.1 hn,fresh_concat.mpr ⟨hl.1.2,fun _ h => nomatch h⟩⟩
  rw [show l ++ duo i x y = l ++ [a] ++ [OnlineChecker.Probe.updateProbe 0 i x.val y.val] by
    simp [a,duo]]
  refine ⟨⟨Admissible.updateStale.update_probe ha (by simp [he])
    (by simp [he,Ne.symm (Fin.val_ne_of_ne hne)])
    0,?_⟩,?_,?_⟩
  · apply namesBelow_concat.mpr
    refine ⟨namesBelow_concat.mpr ⟨hl.2.mono le_rfl (Nat.le_succ _) le_rfl,by
      simp [a,Op.key,Op.val]⟩,by simp [OnlineChecker.Probe.updateProbe,Op.key,Op.val]⟩
  · rw [versions_concat,OnlineChecker.Probe.lastWrite_updateProbe,he]
    rfl
  · intro k hk
    have h₁ : ¬ a.txn.Writes k := fun h => hk.ne (List.mem_singleton.mp h)
    have h₂ : ¬ (OnlineChecker.Probe.updateProbe 0 i x.val y.val).txn.Writes k :=
      fun h => hk.ne (List.mem_singleton.mp h)
    rw [versions_concat,versions_concat,Txn.lastWrite_eq_none.mpr h₁,
      Txn.lastWrite_eq_none.mpr h₂]
    rfl

private theorem separate (hi : Level.si ≤ I) (C : OnlineChecker ℕ ℕ)
    (hc : C.Monitors I (Admissible.updateStale 2))
    (hl : SI.Within 1 K V 1 l) (hv : versions l i = [y,x]) :
    C.verdict (C.step (C.run l) (OnlineChecker.Probe.readProbe 0 i x)) ≠
      C.verdict (C.step (C.run l) (OnlineChecker.Probe.readProbe 0 i y)) := by
  have ha : Admissible.updateStale 2 l := ⟨hl.1.1,hl.1.2.mono (by decide)⟩
  have hy : Admissible.updateStale 1 (l ++ [OnlineChecker.Probe.readProbe 0 i y]) :=
    (Admissible.updateStale.read_iff hl.1).mpr (by simp [hv])
  have ht := (hc _ ⟨hy.1,hy.2.mono (by decide)⟩).mpr
    (sat_of_fresh_one I hy.1.writerFirst.1 hy.2)
  simp only [verdictAfter,run_concat] at ht
  have h := SI.Front.run_spec ha.1 ha.2
  cases he : (SI.Front.checker ℕ ℕ 2).run l with
  | none =>
    rw [he] at h
    exact (h (sat_of_fresh_one .si ha.1.writerFirst.1 hl.1.2)).elim
  | some σ =>
    rw [he] at h
    change SI.Front.Inv 2 l σ at h
    obtain ⟨hx,hp⟩ := h.read_parent (i := 0) (v := x) (k := i) ha (by simp [hv]) 0
    obtain ⟨t,hw⟩ := SI.Front.writer_of_get (show (versions l i)[0]? = some y by simp [hv])
    obtain ⟨a,ha',hs,_⟩ := exists_arrival_of_mem_ofTrace hw.mem
    have := (hl.2 a ha').1
    intro e
    have bad := (hc _ hx).mp (by simpa only [verdictAfter,run_concat] using e.trans ht)
    apply hp.mp (bad.mono hi)
    exact (h.covers hw (by simp [hv]) rfl).mpr ⟨t,.refl,hw.mem,by omega⟩

/-- Concatenate zero to `n` inputs of the form `duo k x y` for consecutive keys
starting at `i`. For each key, choose distinct values `x` and `y` below `V`. -/
def tails (V i : ℕ) : ℕ → Finset (List (Arrival ℕ ℕ))
  | 0 => {[]}
  | n+1 => insert [] (((univ : Finset (Fin V × Fin V)).filter fun z => z.1 ≠ z.2).biUnion
      fun p => (tails V (i+1) n).image (duo i p.1 p.2 ++ ·))

private theorem empty_mem : [] ∈ tails V i n := by
  cases n <;> simp [tails]

private theorem tail_mem {x y : Fin V} (hne : x ≠ y) (hw : w ∈ tails V (i+1) n) :
    duo i x y ++ w ∈ tails V i (n+1) := by
  rw [tails]
  exact mem_insert_of_mem (mem_biUnion.mpr
    ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hne⟩,mem_image.mpr ⟨w,hw,rfl⟩⟩)

/-- After an input in `SI.Within 1 i V 1`, a tail with at most `n` pairs
satisfies the limits for `i+n` keys and preserves the versions of all keys below `i`. -/
theorem tail_spec (hl : SI.Within 1 i V 1 l) (hw : w ∈ tails V i n) :
    SI.Within 1 (i+n) V 1 (l ++ w) ∧ ∀ k < i, versions (l ++ w) k = versions l k := by
  induction n generalizing l i w with
  | zero =>
    rw [tails,mem_singleton] at hw
    simp [hw,hl]
  | succ n ih =>
    rw [tails,mem_insert] at hw
    rcases hw with rfl | hw
    · rw [List.append_nil]
      exact ⟨⟨hl.1,hl.2.mono le_rfl (by omega) le_rfl⟩,fun _ _ => rfl⟩
    obtain ⟨⟨x,y⟩,h,hw⟩ := mem_biUnion.mp hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨he,_,hv⟩ := extend hl (show x ≠ y from (mem_filter.mp h).2)
    obtain ⟨ha,hp⟩ := ih he hu
    rw [← List.append_assoc,show i + n.succ = i+1+n by omega]
    exact ⟨ha,fun k hk => (hp k (by omega)).trans (hv k hk)⟩

variable (C : OnlineChecker ℕ ℕ)

private theorem colors (hi : Level.si ≤ I) (hc : C.Monitors I (Admissible.updateStale 2))
    (hl : SI.Within 1 i V 1 l) (u : Finset C.State)
    (hu : ∀ x y : Fin V, x ≠ y → ∃ z ∈ u, ∃ w ∈ tails V (i+1) n,
      w.foldl C.step (C.run (l ++ duo i x y)) = z) : V ≤ 2 ^ u.card := by
  classical
  let color (x : Fin V) (z : ↥u) :=
    C.verdict (C.step z.val (OnlineChecker.Probe.readProbe 0 i x.val))
  have inj : Function.Injective color := by
    intro x y he
    by_contra hne
    obtain ⟨z,hz,w,hw,rfl⟩ := hu x y hne
    obtain ⟨ha,hv,_⟩ := extend hl hne
    obtain ⟨ht,hp⟩ := tail_spec ha hw
    apply separate hi C hc ht ((hp i (Nat.lt_succ_self _)).trans hv)
    rw [run_append]
    exact congrFun he ⟨_,hz⟩
  simpa only [Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] using
    Fintype.card_le_of_injective color inj

private theorem count [DecidableEq C.State] (hi : Level.si ≤ I)
    (hc : C.Monitors I (Admissible.updateStale 2))
    (hh : C.UsesBits (SI.Within 2 K V S) b) (hs : 1 ≤ S) (hr : 0 < R)
    (hv : 2^(R*(b+1)) < V) (hl : SI.Within 1 i V 1 l) (hk : i+n = K) :
    let U := (tails V i n).image fun w => C.run (l ++ w)
    R^n ≤ U.card ∧ U.card ≤ 2^b := by
  induction n generalizing i l with
  | zero =>
    simp [tails]
    exact Nat.two_pow_pos _
  | succ n ih =>
    let U := (tails V i (n+1)).image fun w => C.run (l ++ w)
    have upper : U.card ≤ 2^b := by
      obtain ⟨enc,henc⟩ := hh
      rw [← Fintype.card_fin (2^b),← card_univ]
      apply card_le_card_of_injOn enc (fun _ _ => mem_univ _)
      have good (w) (hw : w ∈ tails V i (n+1)) : SI.Within 2 K V S (l ++ w) := by
        obtain ⟨ha,_⟩ := tail_spec hl hw
        exact ⟨⟨ha.1.1,ha.1.2.mono (by decide)⟩,ha.2.mono hs hk.le le_rfl⟩
      intro p hp q hq
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
      exact henc _ _ (good w hw) (good v hv)
    refine ⟨?_,upper⟩
    classical
    let s := U.filter fun z => ∃ x y : Fin V, x ≠ y ∧ C.run (l ++ duo i x y) = z
    let t (z : C.State) := (tails V (i+1) n).image fun w => w.foldl C.step z
    have mem (x y : Fin V) (hne : x ≠ y) : C.run (l ++ duo i x y) ∈ s := by
      refine mem_filter.mpr ⟨mem_image.mpr ⟨_,tail_mem hne empty_mem,?_⟩,x,y,hne,rfl⟩
      rw [List.append_nil]
    have ht (z) (hz : z ∈ s) : t z ⊆ U := by
      obtain ⟨x,y,hne,rfl⟩ := (mem_filter.mp hz).2
      intro a ha
      obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨_,tail_mem hne hw,by rw [← List.append_assoc,run_append]⟩
    by_contra! hsmall
    change U.card < R^(n+1) at hsmall
    rw [Nat.pow_succ'] at hsmall
    have big (z) (hz : z ∈ s) : U.card ≤ R*(t z).card := by
      obtain ⟨x,y,hne,rfl⟩ := (mem_filter.mp hz).2
      apply hsmall.le.trans
      apply Nat.mul_le_mul_left
      have h := (ih (extend hl hne).1 (by omega)).1
      simpa only [t,run_append _ (l ++ duo i x y)] using h
    have hU : U.Nonempty := ⟨_,mem_image.mpr ⟨[],empty_mem,rfl⟩⟩
    obtain ⟨u,hu,hit⟩ := Cover.hit_all hU hr s t ht big
      ((card_le_card (filter_subset _ _)).trans upper)
    refine hv.not_ge ((colors (n := n) C hi hc hl u ?_).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two hu))
    intro x y hne
    obtain ⟨z,hz,he⟩ := hit _ (mem x y hne)
    exact ⟨z,hz,mem_image.mp he⟩

/-- Let `1 ≤ S` and `0 < R`. At any level from SI to SER, let a checker correct
on `Admissible.updateStale 2` use `b` bits on `SI.Within 2 K V S`. If
`2^(R*(b+1)) < V`, the code space contains at least `R^K` elements. -/
theorem pair_card_of_le (hi : Level.si ≤ I) (hc : C.Monitors I (Admissible.updateStale 2))
    (hh : C.UsesBits (SI.Within 2 K V S) b) (hs : 1 ≤ S) (hr : 0 < R)
    (hv : 2^(R*(b+1)) < V) : R^K ≤ 2^b := by
  classical
  have h := count (n := K) (i := 0) (l := []) C hi hc hh hs hr hv
    (SI.Within.nil 1 0 V 1) (Nat.zero_add _)
  exact h.1.trans h.2

/-- At depth two and with at least one session, suppose a checker correct for SI
on `Admissible.updateStale 2` uses `b` bits on `SI.Within 2 K V S`. For every positive
`R` with `2^(R*(b+1)) < V`, its code space contains at least `R^K` elements. -/
theorem pair_card (hc : C.Monitors .si (Admissible.updateStale 2))
    (hh : C.UsesBits (SI.Within 2 K V S) b) (hs : 1 ≤ S) (hr : 0 < R)
    (hv : 2^(R*(b+1)) < V) : R^K ≤ 2^b :=
  pair_card_of_le C le_rfl hc hh hs hr hv

end IsolationMonitoring.SI.Front.Pair
