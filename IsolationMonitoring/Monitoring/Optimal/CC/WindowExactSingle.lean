module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactCompare
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFutures
public import IsolationMonitoring.Monitoring.SingleSession.StoreLowerBound

/-!
# One value per key in the CC comparison

Session 0 writes each key once in one of two transactions. It writes key 0
in the first transaction. For each other key, a mark in the row of version
`(0,0)` gives the choice of transaction. All inputs have the same version lists.
At depth at least two the marks are visible to common admissible continuations.

`needsBits_single_value` gives `K - 1` bits for positive session limits and one
allowed value. `usesBits_query_all` compares the query checker with every correct
CC checker for all limits, including zero limits and one allowed value.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open OnlineChecker

namespace Batch

open History Staleness SingleSession

variable {n : ℕ} {f g : Fin n → Bool}

private def early (f : Fin n → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => if h : k < n then f ⟨k, h⟩ else false

private def batch (f : Fin n → Bool) (b : Bool) :=
  writeFun ((List.range (n + 1)).filter fun k => early f k == b) (fun _ => 0)

private def input (f : Fin n → Bool) := [batch f true, batch f false]

private theorem last (f : Fin n → Bool) (b : Bool) (k : ℕ) :
    (batch f b).txn.lastWrite k = if k < n + 1 ∧ early f k = b then some 0 else none := by
  simp [batch, lastWrite_writeFun]

private theorem vers (f : Fin n → Bool) (k : ℕ) :
    versions (input f) k = if k < n + 1 then [0] else [] := by
  by_cases h : k < n + 1 <;> cases he : early f k <;> simp [versions, input, last, h, he]

private theorem allowed (d : ℕ) (f : Fin n → Bool) : All.Within d (n + 1) 1 1 (input f) := by
  have h (a) (m : a ∈ input f) : ∃ b, a = batch f b := by
    simp only [input, List.mem_cons, List.not_mem_nil, or_false] at m
    exact m.elim (fun e => ⟨_, e⟩) (fun e => ⟨_, e⟩)
  have hr : ∀ a ∈ input f, a.txn.IntConsistent ∧ a.txn.extReads = [] := by
    intro a ha
    obtain ⟨_, rfl⟩ := h a ha
    exact writeFun_readsNothing _ _
  refine ⟨⟨Admissible.writerFirst_of_extReads_eq_nil ?_ hr,
    fresh_of_extReads_eq_nil (fun a ha => (hr a ha).2)⟩, ?_⟩
  · rw [differentiated_ofTrace_iff, input, List.pairwise_cons]
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro a m k v hh hw
    obtain rfl := List.mem_singleton.mp m
    rw [last] at hh hw
    split at hh <;> split at hw <;> simp_all
  intro a ha
  obtain ⟨_, rfl⟩ := h a ha
  refine ⟨Nat.zero_lt_one, ?_⟩
  intro o ho
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ho
  exact ⟨List.mem_range.mp (List.mem_filter.mp hk).1, Nat.zero_lt_one⟩

private def state (f : Fin n → Bool) :=
  let σ := State.empty.push 2 (batch f true) ∅
  σ.push 2 (batch f false) σ.paths

private theorem run (f : Fin n → Bool) : (windowChecker 2).run (input f) = some (state f) := by
  have he (b : Bool) : (batch f b).txn.extReads = [] := (writeFun_readsNothing _ _).2
  simp [windowChecker, OnlineChecker.run, input, State.step, he, scan, state, State.empty]

private theorem cell (f : Fin n → Bool) (k : ℕ) (hk : k < n + 1) :
    ((k, 0), 0) ∈ (state f).cells := by
  obtain ⟨_, _, hc, _⟩ := Observe.graph le_rfl (allowed 2 f).1 (run f)
  exact (hc _ _).mpr ⟨by decide, by simp [vers, hk]⟩

private theorem mark (f : Fin n → Bool) (i : Fin n) :
    (.inr (0, 0), (i.val + 1, 0), some 0) ∈ (state f).paths ↔ f i = true := by
  let W := (batch f true).txn.writes
  let a := (i.val + 1, 0)
  have hw : (0, 0) ∈ W := by simp [W, Txn.mem_writes, last, early]
  have hu : (0, 0) ∉ (batch f false).txn.writes := by simp [Txn.mem_writes, last, early]
  have ha : a ∈ W ↔ f i = true := by
    simp [a, W, Txn.mem_writes, last, early, i.isLt]
  have hx : (0, 0) ∈ (state f).cells.image Prod.fst :=
    Finset.mem_image_of_mem Prod.fst (cell f 0 (Nat.succ_pos _))
  have hy : a ∈ (state f).cells.image Prod.fst :=
    Finset.mem_image_of_mem Prod.fst (cell f _ (Nat.succ_lt_succ i.isLt))
  have hm (x) (h : x ∈ W) : x ∈ (slide 2 ∅ (batch f true).txn).image Prod.fst :=
    Finset.mem_image_of_mem Prod.fst
      (show (x, 0) ∈ slide 2 ∅ (batch f true).txn from
        mem_slide.mpr ⟨by decide, .inr ⟨h, rfl⟩⟩)
  have hi : Sum.inr (0, 0) ∉ indices (batch f false).sid (batch f false).txn.writes := by
    simp [indices, hu]
  have hj : Sum.inr (0, 0) ∈ indices (batch f true).sid (batch f true).txn.writes := by
    simp [indices, show (0, 0) ∈ (batch f true).txn.writes from hw]
  have hp : parents ∅ (batch f true).sid (batch f true).txn.extReads = ∅ := by
    rw [show (batch f true).txn.extReads = [] from (writeFun_readsNothing _ _).2]
    simp [parents, lookup]
  change (.inr (0, 0), a, some 0) ∈ (state f).paths ↔ _
  unfold state State.push State.empty
  simp only [mem_replaceRows, keep, decide_eq_true_eq, ite_eq_right hi, ite_eq_left hj, hp]
  exact ⟨fun h => ha.mp (by simpa [W] using slide_subset h.2.2.2.1), fun h =>
    ⟨hx, hy, hm _ hw, hm _ (ha.mpr h), mem_written.mpr
      (.inr ⟨.inl (ha.mpr h), (0, 0), hw, .inl rfl⟩)⟩⟩

private theorem different (hne : f ≠ g) :
    Distinguishable .cc (Admissible.stale 2) (input f) (input g) := by
  by_contra hn
  have hl := (allowed 2 f).1
  have hr := (allowed 2 g).1
  have hf := sameFutures_of_versions hl hr fun k => (vers f k).trans (vers g k).symm
  have h := (visible_marks hl hr hf hn (run f) (run g)).2
  apply hne
  funext i
  have eq := h (.inr (0, 0)) (i.val + 1, 0) (some 0)
    (.inr ⟨_, cell f _ (Nat.succ_lt_succ i.isLt), rfl, Nat.lt_succ_self 1⟩)
  exact Bool.eq_iff_iff.mpr ((mark f i).symm.trans (eq.trans (mark g i)))

end Batch

variable {d K V S b : ℕ} {C : OnlineChecker ℕ ℕ}

/-- For `2 ≤ d` and `1 ≤ S`, every checker correct for CC on all of `Admissible.stale d`
needs at least `K - 1` bits on `All.Within d K 1 S`. Only the measured prefixes
must use value zero and session indices below `S`. -/
theorem needsBits_single_value (hd : 2 ≤ d) (hs : 1 ≤ S) :
    NeedsBits .cc (Admissible.stale d) (All.Within d K 1 S) (K - 1) := by
  cases K with
  | zero => exact fun _ _ _ _ => Nat.zero_le _
  | succ n =>
    apply NeedsBits.of_distinguishable_card (fun f : Fin n → Bool => Batch.input f)
    · intro f
      have h := Batch.allowed d f
      exact ⟨h.1, h.2.mono hs le_rfl le_rfl⟩
    · exact fun _ _ h => (Batch.different h).mono fun _ ha => ha.mono hd
    · simp

private theorem two_sessions (hd : 2 ≤ d) (hs : 2 ≤ S)
    (hm : C.Monitors .cc (Admissible.stale d)) (hb : C.UsesBits (All.Within d 1 1 S) b) :
    1 ≤ b := by
  let l := [ManyKeys.writeAt 0 (0, 0)]
  let r := [ManyKeys.writeAt 1 (0, 0)]
  have hl : Admissible.stale 2 l := ⟨by decide +kernel, fresh_of_extReads_eq_nil (by decide)⟩
  have hr : Admissible.stale 2 r := ⟨by decide +kernel, fresh_of_extReads_eq_nil (by decide)⟩
  have hw : SameWindow 2 l r := fun _ => rfl
  have he : (queryChecker 2).run l ≠ (queryChecker 2).run r := by decide +kernel
  have h := not_not.mp (mt (run_query_eq_iff_of_window hl hr hw).mpr he)
  have hn : C.run l ≠ C.run r := hm.run_ne_of_distinguishable (h.mono fun _ a => a.mono hd)
  have nl : NamesBelow 2 1 1 l := by decide
  have nr : NamesBelow 2 1 1 r := by decide
  obtain ⟨enc, inj⟩ := hb
  by_contra! hzero
  obtain rfl : b = 0 := by omega
  exact hn (inj l r ⟨hl.mono hd, nl.mono hs le_rfl le_rfl⟩
    ⟨hr.mono hd, nr.mono hs le_rfl le_rfl⟩ (Fin.ext (by omega)))

/-- For any limits, suppose `C` monitors CC on all of `Admissible.stale d` and uses
`b` bits on `All.Within d K V S`. On this class the query checker uses at most
`135 * b` bits, with one extra bit allowed only for `2 ≤ d` and `K = V = S = 1`. -/
theorem usesBits_query_all (hm : C.Monitors .cc (Admissible.stale d))
    (hb : C.UsesBits (All.Within d K V S) b) :
    (queryChecker d).UsesBits (All.Within d K V S)
      (135 * b + if 2 ≤ d ∧ K = 1 ∧ V = 1 ∧ S = 1 then 1 else 0) := by
  by_cases hd : d ≤ 1
  · exact ((usesBits_query (fun _ h => h) (usesBits_zero hd)).mono
      (fun _ h => h.1)).mono_bits (Nat.zero_le _)
  have hd' : 2 ≤ d := by omega
  rcases Nat.eq_zero_or_pos S with rfl | hs
  · have empty (l) (h : All.Within d K V 0 l) : l = [] := by
      cases l with
      | nil => rfl
      | cons a l => exact False.elim (Nat.not_lt_zero _ (h.2 a List.mem_cons_self).1)
    exact ⟨fun _ => ⟨0, Nat.two_pow_pos _⟩, fun l r hl hr _ =>
      congrArg (queryChecker d).run ((empty l hl).trans (empty r hr).symm)⟩
  rcases Nat.eq_zero_or_pos K with rfl | hk
  · apply (usesBits_query_window hm hb).mono_bits
    simp only [Query.windowBits, Nat.zero_mul]
    omega
  rcases V with _ | _ | V
  · apply (usesBits_query_window hm hb).mono_bits
    simp only [Query.windowBits, Nat.min_zero, Nat.mul_zero, Nat.zero_mul]
    omega
  · have h := needsBits_single_value hd' hs C hm b hb
    apply (usesBits_query_window hm hb).mono_bits
    rw [Query.windowBits, min_eq_right (by omega : 1 ≤ d), Nat.clog_eq_one le_rfl le_rfl,
      Nat.mul_one, Nat.mul_one]
    by_cases hks : K = 1 ∧ 2 ≤ S
    · obtain ⟨rfl, hs'⟩ := hks
      have := two_sessions hd' hs' hm hb
      omega
    split <;> omega
  · exact (usesBits_query_factor hd' hk (by omega) hs hm hb).mono_bits (Nat.le_add_right _ _)

end IsolationMonitoring.Optimal.CC.Window
