module

public import IsolationMonitoring.Checker.Reference
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactZero

/-!
# Value names in CC windows

Suppose two inputs satisfy the level and their windows have no common version.
In any common continuation at depth `d`, every external read has a writer in the
continuation. Thus no such continuation separates the inputs.

After one write in a fixed session to a fixed key, `nameChecker` can forget the
value. An external read with no writer in the suffix gives the missing version.
This checker stores the suffix. Its zero bit bound applies only to single writes.
For `d ≥ 2`, the query checker needs at least `Nat.clog 2 V` bits on these single
writes with values below `V`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open History ManyKeys OnlineChecker Staleness

variable {d K V S b s k : ℕ} {l r : List (Arrival ℕ ℕ)}

namespace Name

/-- Restore an initial write by session `s` from the first external read without
a writer in `w`. If every external read has a writer in `w`, return `w`. -/
def restore (s : ℕ) (w : List (Arrival ℕ ℕ)) : List (Arrival ℕ ℕ) :=
  match (w.flatMap fun a => a.txn.extReads).find? (fun x => decide (x.2 ∉ versions w x.1)) with
  | none => w
  | some x => writeAt s x :: w

private theorem single (s k v : ℕ) : Admissible.stale 1 [writeAt s (k, v)] := by
  refine ⟨Admissible.writerFirst_of_extReads_eq_nil ?_ ?_, fresh_of_extReads_eq_nil ?_⟩
  · exact differentiated_ofTrace_iff.mpr (List.pairwise_singleton _ _)
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨rfl, rfl⟩
  · simp

private theorem restore_sat {v : ℕ} {w : List (Arrival ℕ ℕ)}
    (ha : Admissible.writerFirst (writeAt s (k, v) :: w)) :
    ofTrace (restore s w) ⊨ .cc ↔ ofTrace (writeAt s (k, v) :: w) ⊨ .cc := by
  unfold restore
  split
  next hn =>
    have hw : (ofTrace w).ReadsResolved := by
      apply readsResolved_ofTrace_iff.mpr
      intro a ma x hx
      have h := List.find?_eq_none.mp hn x (List.mem_flatMap.mpr ⟨a, ma, hx⟩)
      exact mem_versions.mp (by simpa using h)
    have hs := single s k v
    change _ ↔ ofTrace ([writeAt s (k, v)] ++ w) ⊨ .cc
    rw [sat_append_iff ha.1 hs.1.readsResolved hw, and_iff_right (sat_of_fresh_one _ hs.1.1 hs.2)]
  next x he =>
    obtain ⟨a, ma, hx⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some he)
    obtain ⟨c, mc, hc⟩ := readsResolved_ofTrace_iff.mp ha.readsResolved a
      (List.mem_cons_of_mem _ ma) x hx
    rcases List.mem_cons.mp mc with rfl | mc
    · have hm : x ∈ (writeAt s (k, v)).txn.writes := Txn.mem_writes.mpr hc
      rw [writes_writeAt, Finset.mem_singleton] at hm
      rw [hm]
    have hn : x.2 ∉ versions w x.1 := by simpa using List.find?_some he
    exact False.elim (hn (mem_versions.mpr ⟨c, mc, hc⟩))

/-- Test whether the arrival consists of one write by session `s` to key `k`. -/
def first (s k : ℕ) (a : Arrival ℕ ℕ) : Bool :=
  decide (a = writeAt s (k, (a.txn.lastWrite k).getD 0))

end Name

open Name

/-- Omit the first arrival if it is one write by session `s` to key `k`.
Store the remaining input and a bit for the omission. Use `Name.restore`
before the saturation test when the first arrival was omitted. -/
def nameChecker (s k : ℕ) : OnlineChecker ℕ ℕ where
  State := Bool × List (Arrival ℕ ℕ)
  init := (false, [])
  step
    | (false, []), a => if first s k a then (true, []) else (false, [a])
    | (t, w), a => (t, w ++ [a])
  verdict p := Reference.saturation .cc (ofTrace (if p.1 then restore s p.2 else p.2))

/-- Compare the omission bits and the stored suffixes separately. -/
instance (s k : ℕ) : DecidableEq (nameChecker s k).State :=
  show DecidableEq (Bool × List (Arrival ℕ ℕ)) from
    fun (x, w) (y, u) => decidable_of_iff (x = y ∧ w = u) (by simp only [Prod.mk.injEq])

private theorem run_name (s k : ℕ) (a : Arrival ℕ ℕ) (w : List (Arrival ℕ ℕ)) :
    (nameChecker s k).run (a :: w) =
      if first s k a then (true, w) else (false, a :: w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w c ih =>
    rw [← List.cons_append, run_concat, ih]
    split <;> rfl

/-- For each session `s` and key `k`, the checker that can omit the first write
monitors CC on all writer-first inputs. -/
theorem monitors_name (s k : ℕ) :
    (nameChecker s k).Monitors .cc Admissible.writerFirst := by
  intro l hl
  cases l with
  | nil => exact Reference.saturation_decides le_rfl _ trivial
  | cons a w =>
    rw [verdictAfter, run_name]
    split
    next he =>
      have ha := of_decide_eq_true he
      have hd : ∃ v, a = writeAt s (k, v) := ⟨_, ha⟩
      obtain ⟨v, rfl⟩ := hd
      exact (Reference.saturation_decides le_rfl _ trivial).trans (restore_sat hl)
    next => exact Reference.saturation_decides le_rfl _ trivial

/-- Inputs with one arrival that writes a value below `V` to key `k` in session `s`. -/
def SingleWrite (s k V : ℕ) (l : List (Arrival ℕ ℕ)) : Prop :=
  ∃ v < V, l = [writeAt s (k, v)]

/-- With any value limit, the checker that can omit the first write uses zero bits
on single writes in the fixed session to the fixed key. -/
theorem usesBits_name (s k V : ℕ) : (nameChecker s k).UsesBits (SingleWrite s k V) 0 := by
  refine ⟨fun _ => 0, ?_⟩
  rintro _ _ ⟨v, _, rfl⟩ ⟨u, _, rfl⟩ _
  rw [run_name, run_name]
  simp [first, writeAt, Txn.lastWrite, Txn.bufAux]
  rfl

/-- At depth at least two, a code of `b` bits for the query checker on single writes
in a fixed session to a fixed key with values below `V` needs `Nat.clog 2 V ≤ b`. -/
theorem single_write_le (hd : 2 ≤ d)
    (hb : (queryChecker d).UsesBits (SingleWrite s k V) b) : Nat.clog 2 V ≤ b := by
  obtain ⟨enc, inj⟩ := hb
  let f (v : Fin V) := enc ((queryChecker d).run [writeAt s (k, v.val)])
  have hf : Function.Injective f := by
    intro v u h
    have he := inj _ _ ⟨_, v.isLt, rfl⟩ ⟨_, u.isLt, rfl⟩ h
    have hl := Name.single s k v.val
    have hr := Name.single s k u.val
    have hw := sameWindow_of_run_query_eq hd (hl.mono (by omega)) (hr.mono (by omega))
      (sat_of_fresh_one _ hl.1.1 hl.2) (sat_of_fresh_one _ hr.1.1 hr.2) he k
    cases d with
    | zero => omega
    | succ d =>
      apply Fin.ext
      simpa [versions, writeAt, Txn.lastWrite, Txn.bufAux] using hw
  exact Nat.clog_le_of_le_pow (by simpa using Fintype.card_le_of_injective f hf)

end IsolationMonitoring.Optimal.CC.Window
