module

public import IsolationMonitoring.Monitoring.Staleness.LowerBound

/-!
# Two reads in separate transactions for CC through SER

The probe `raCont` writes a version before its second read. For `2 ≤ N` it requires `N < d`
to distinguish all orders. The probe `Window.separateReads` uses two transactions in session 1.
Each transaction reads one value. Both reads use the same window of versions.

* `Window.stale_separateReads_iff` gives the same window condition as `Window.stale_rcCont_iff`.
* `Window.sat_separateReads_iff` shows that CC through SER permit reads of two different values
  exactly when the reads follow the writer order.
* `Window.distinguishable_of_separateReads` distinguishes different orders for `.cc ≤ I` on each set
  of inputs that contains all these probes.
* `Window.distinguishable_stale_of_cc_le` distinguishes the prefixes `u π` and `u σ` for
  `π ≠ σ`, `N ≤ d`, and `.cc ≤ I`.
* `Window.distinguishable_twoSessionInputs_of_cc_le` gives this result on `twoSessionInputs d V N`
  when `N ≤ V` also holds. Only session identifiers 0 and 1 can occur.
  This set is finite. See `Window.exists_finite_monitors_twoSessionInputs`.
* `Window.factorial_le_card_of_cc_le` and `Window.factorial_le_two_pow_of_cc_le` give
  `N ! ≤ Fintype.card C.State` and `N ! ≤ 2 ^ b` for a correct checker on this set, under the same
  conditions. The bit bound applies to its states on `writerPrefixes N`.

In particular, for CC through SER, `N = V = d` gives at least `d !` states with one key and two
sessions. Each transaction of the prefixes and the probes has one operation.
-/

@[expose] public section

namespace IsolationMonitoring.Staleness.Window

open History OneKey OnlineChecker
open scoped Nat

variable {N d V b : ℕ} {π σ : Equiv.Perm (Fin N)} {I : Level} {C : OnlineChecker ℕ ℕ}

/-- Two transactions of session 1 read `x` and `y` from key 0 in this order. -/
def separateReads (x y : ℕ) : List (Arrival ℕ ℕ) :=
  [⟨1, ⟨[.read 0 x]⟩⟩, ⟨1, ⟨[.read 0 y]⟩⟩]

/-! ### The window and the size of the input -/

/-- The exact condition for arrival staleness with the two separate reads. Both reads use the window
at the end of the writer prefix. -/
theorem stale_separateReads_iff (π : Equiv.Perm (Fin N)) (x y : Fin N) :
    Admissible.stale d (u π ++ separateReads x y) ↔
      N - (π.symm x).val ≤ d ∧ N - (π.symm y).val ≤ d := by
  rw [separateReads, List.append_cons, stale_append_read_iff, stale_append_read_iff]
  simp [stale_u, versions_concat, versions_u, Txn.lastWrite, Txn.bufAux, mem_take_reverse_order_iff]

/-- The two reads stay within the bounds on the finite set for `N ≤ min d V`. -/
theorem twoSessionInputs_separateReads (π : Equiv.Perm (Fin N)) (x y : Fin N)
    (hd : N ≤ d) (hv : N ≤ V) : twoSessionInputs d V N (u π ++ separateReads x y) := by
  have hs := (stale_separateReads_iff (d := d) π x y).mpr (by omega)
  refine ⟨⟨hs.1, ?_⟩, ⟨by simp [separateReads],
    by simp [Params.ops_append, separateReads, Txn.size], ?_⟩, hs, ?_⟩
  · exact List.forall_mem_append.mpr ⟨(oneSession_u π).oneKey.2, by simp [separateReads]⟩
  · exact List.forall_mem_append.mpr ⟨(small_u π).2.2,
      by simp [separateReads, x.isLt.le, y.isLt.le]⟩
  · exact List.forall_mem_append.mpr ⟨boundedInput_u π hv,
      by simp [separateReads, x.isLt.trans_le hv, y.isLt.trans_le hv]⟩

/-! ### The verdict of the two reads -/

/-- Let the history be differentiated, let `p` have no duplicate, and let `x` be before `y` in `p`.
Then each reader can run just after its writer. Thus the history satisfies SER. -/
theorem ser_separateReads_of_ltOf {p : List ℕ} {x y : ℕ}
    (hd : (ofTrace (writes p ++ separateReads x y)).Differentiated) (hp : p.Nodup)
    (hlt : ltOf p x y) : ofTrace (writes p ++ separateReads x y) ⊨ .ser := by
  obtain ⟨q₁, r, rfl⟩ := List.append_of_mem hlt.1
  obtain ⟨q₂, q₃, rfl⟩ := List.append_of_mem ((ltOf_append_cons_right hp).mp hlt)
  refine sat_ser_of_exec (l' := writes q₁ ++ ⟨0, writeTxn x⟩ :: ⟨1, ⟨[.read 0 x]⟩⟩ ::
    (writes q₂ ++ ⟨0, writeTxn y⟩ :: ⟨1, ⟨[.read 0 y]⟩⟩ :: writes q₃)) (fun s => ?_) hd ?_
  · by_cases h₀ : 0 = s
    · subst s
      simp [writes, separateReads, List.filter_map, Function.comp_def]
    · by_cases h₁ : 1 = s <;>
        simp [writes, separateReads, List.filter_map, Function.comp_def, h₀, h₁]
  · simp only [List.map_append, List.map_cons, execAll_append, execAll_writes, execAll,
      Txn.exec, writeTxn, runOps, Function.update_self, ite_true, Option.bind_some,
      Option.isSome_some]

/-- Let `x` and `y` be two different members of `p`, and let the differentiated history satisfy CC.
Then `x` is before `y` in `p`. The proof uses a path from the writer of `x` to the second reader. -/
theorem ltOf_of_cc_separateReads {p : List ℕ} {x y : ℕ}
    (hd : (ofTrace (writes p ++ separateReads x y)).Differentiated)
    (hx : x ∈ p) (hy : y ∈ p) (hne : x ≠ y)
    (hsat : ofTrace (writes p ++ separateReads x y) ⊨ .cc) : ltOf p x y := by
  let H := ofTrace (writes p ++ separateReads x y)
  have hs : H.session 1 = [⟨[.read 0 x]⟩, ⟨[.read 0 y]⟩] := by
    unfold H
    rw [session_writes_append]
    simp [separateReads]
  have hr₀ : (H.toAbs.reads ⟨1, 0⟩)[0]? = some (0, ⟨0, p.idxOf x⟩) :=
    reads_of_single_read hd hx (by rw [txn, hs]; rfl)
  have hr₁ : (H.toAbs.reads ⟨1, 1⟩)[0]? = some (0, ⟨0, p.idxOf y⟩) :=
    reads_of_single_read hd hy (by rw [txn, hs]; rfl)
  have hso : H.so ⟨1, 0⟩ ⟨1, 1⟩ :=
    ⟨rfl, Nat.zero_lt_one, by rw [mem_def, hs]; exact Nat.lt_succ_self 1⟩
  have hpath : Relation.TransGen H.toAbs.rel ⟨0, p.idxOf x⟩ ⟨1, 1⟩ :=
    .tail (.single (Or.inr (AbsHistory.wr_of_getElem? hr₀))) (Or.inl hso)
  have hi := List.getElem?_idxOf hx
  have hw : H.toAbs.Writes ⟨0, p.idxOf x⟩ 0 := by
    unfold H
    rw [toAbs_writes_iff, txn_writer hi]
    exact writes_writeTxn
  obtain ⟨co, hco⟩ := hsat
  have := hco.strictTotal
  have hxy : co ⟨0, p.idxOf x⟩ ⟨0, p.idxOf y⟩ :=
    hco.ax ⟨1, 1⟩ 0 0 _ _ hr₁ (by simp [List.idxOf_inj hx, hne]) hw hpath
  refine (ltOf_total hx hy hne).resolve_right fun hyx => ?_
  have hback : co ⟨0, p.idxOf y⟩ ⟨0, p.idxOf x⟩ :=
    hco.rel_le _ _ (Or.inl ⟨rfl, hyx.2.2, mem_writer hi⟩)
  exact Std.Irrefl.irrefl (r := co) _ (IsTrans.trans _ _ _ hxy hback)

/-- For CC through SER and `x ≠ y`, the history with the two reads satisfies the level exactly when
`x` is before `y` in the writer order. -/
theorem sat_separateReads_iff (hi : .cc ≤ I) (π : Equiv.Perm (Fin N)) {x y : Fin N} (hxy : x ≠ y) :
    ofTrace (u π ++ separateReads x y) ⊨ I ↔ ltOf (order π) x y := by
  have hd := (twoSessionInputs_separateReads π x y le_rfl le_rfl).1.1.1
  constructor
  · intro h
    exact ltOf_of_cc_separateReads hd ((mem_order π).mpr x.isLt) ((mem_order π).mpr y.isLt)
      (Fin.val_ne_of_ne hxy) (h.mono hi)
  · intro h
    exact (ser_separateReads_of_ltOf hd (nodup_order π) h).mono (Level.le_ser I)

/-! ### Distinguishability and the bounds -/

/-- For CC through SER, the two reads distinguish different writer orders on each set of inputs that
contains all these probes. -/
theorem distinguishable_of_separateReads {P : List (Arrival ℕ ℕ) → Prop} (hi : .cc ≤ I)
    (hp : ∀ (π : Equiv.Perm (Fin N)) (x y : Fin N), P (u π ++ separateReads x y))
    (hne : π ≠ σ) : Distinguishable I P (u π) (u σ) := by
  obtain ⟨x, y, hπ, hσ⟩ := exists_ltOf_of_ne hne
  have hxy : x ≠ y := fun e => ltOf_irrefl _ _ (e ▸ hπ)
  refine ⟨separateReads x y, hp π x y, hp σ x y, fun eq => ?_⟩
  rw [sat_separateReads_iff hi π hxy, sat_separateReads_iff hi σ hxy] at eq
  exact hσ (eq.mp hπ)

/-- For CC through SER, `N ≤ d`, and `N ≤ V`, the two reads distinguish different orders on the
finite set `twoSessionInputs d V N`. -/
theorem distinguishable_twoSessionInputs_of_cc_le (hi : .cc ≤ I) (hd : N ≤ d) (hv : N ≤ V)
    (hne : π ≠ σ) : Distinguishable I (twoSessionInputs d V N) (u π) (u σ) :=
  distinguishable_of_separateReads hi (fun τ x y => twoSessionInputs_separateReads τ x y hd hv) hne

/-- For CC through SER, `N` versions suffice to distinguish the orders of `N` writers. -/
theorem distinguishable_stale_of_cc_le (hi : .cc ≤ I) (hd : N ≤ d) (hne : π ≠ σ) :
    Distinguishable I (Admissible.stale d) (u π) (u σ) :=
  Targets.distinguishable_mono (fun _ h => h.2.2.1)
    (distinguishable_twoSessionInputs_of_cc_le hi hd hd hne)

/-- Let `N ≤ min d V`. For CC through SER, a checker with a finite number of states that is correct
on `twoSessionInputs d V N` has at least `N !` states. -/
theorem factorial_le_card_of_cc_le [Fintype C.State] (hi : .cc ≤ I) (hd : N ≤ d) (hv : N ≤ V)
    (hC : C.Monitors I (twoSessionInputs d V N)) : N ! ≤ Fintype.card C.State :=
  factorial_le_card_of_distinguishable hC fun _ _ h =>
    distinguishable_twoSessionInputs_of_cc_le hi hd hv h

/-- Let `N ≤ min d V`, and let a checker be correct for a level from CC to SER on
`twoSessionInputs d V N`. If it keeps its states on the writer prefixes in `b` bits, then
`N ! ≤ 2 ^ b`. -/
theorem factorial_le_two_pow_of_cc_le (hi : .cc ≤ I) (hd : N ≤ d) (hv : N ≤ V)
    (hC : C.Monitors I (twoSessionInputs d V N)) (hb : C.UsesBits (writerPrefixes N) b) :
    N ! ≤ 2 ^ b :=
  (usesBits_writerPrefixes_iff_of_distinguishable hC
    (fun _ _ h => distinguishable_twoSessionInputs_of_cc_le hi hd hv h)).mp hb

end IsolationMonitoring.Staleness.Window
