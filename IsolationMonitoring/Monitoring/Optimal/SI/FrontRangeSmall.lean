module

public import IsolationMonitoring.Monitoring.Optimal.LowerBound

/-!
# SI at depths zero and one

At depth zero, `Admissible.updateStale` permits no external read. At most one
arrival writes each key. A transaction can write a key more than once and can
read its own writes. At depth one, an external read must return the latest
version of its key. An overwrite still needs an external read of the key.

At both depths the arrival order witnesses serializability. No common admissible
continuation separates two inputs at any isolation level. The checker
`unitChecker` always accepts. Its one state needs zero bits, even without name
limits. Theorem `needsBits_small_iff` excludes each positive lower bound on
any class for checkers correct on all of `Admissible.updateStale d`.
-/

@[expose] public section

namespace IsolationMonitoring.SI.Front

open History Staleness Admissible OnlineChecker

variable {κ ν : Type} {d : ℕ}

/-- A checker with one state that accepts every input. -/
def unitChecker (κ ν : Type) : OnlineChecker κ ν where
  State := Unit
  init := ()
  step _ _ := ()
  verdict _ := true

/-- The only state has a code of zero bits on every class of inputs. -/
theorem usesBits_unit (P : List (Arrival κ ν) → Prop) : (unitChecker κ ν).UsesBits P 0 :=
  ⟨fun _ => ⟨0, Nat.two_pow_pos _⟩, fun _ _ _ _ _ => rfl⟩

variable [DecidableEq κ] [DecidableEq ν] {l : List (Arrival κ ν)}

private theorem no_external (h : updateStale 0 l) (a : Arrival κ ν) (ha : a ∈ l) :
    a.txn.extReads = [] := by
  obtain ⟨p, w, rfl⟩ := List.append_of_mem ha
  exact List.eq_nil_iff_forall_not_mem.mpr fun kv hk =>
    List.not_mem_nil (h.2 p a ⟨w, by simp⟩ kv hk)

private theorem disjoint_writes (h : updateStale 0 l) :
    l.Pairwise fun a b => ∀ k, a.txn.Writes k → ¬ b.txn.Writes k := by
  induction l using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton l a ih =>
    refine List.pairwise_append.mpr ⟨ih (h.of_prefix (List.prefix_append _ _)),
      List.pairwise_singleton _ _, ?_⟩
    intro b hb c hc k hw ht
    obtain rfl := List.mem_singleton.mp hc
    rcases h.1.2 l c (List.prefix_refl _) k ht with hr | hn
    · simp [no_external h c (by simp)] at hr
    · exact hn b hb hw

/-- At depth zero, the transactions must be internally consistent and have no
external reads. No two arrivals can write the same key. These conditions suffice. -/
theorem updateStale_zero_iff :
    updateStale 0 l ↔ (∀ a ∈ l, a.txn.IntConsistent ∧ a.txn.extReads = []) ∧
      l.Pairwise fun a b => ∀ k, a.txn.Writes k → ¬ b.txn.Writes k := by
  constructor
  · intro h
    exact ⟨fun a ha => ⟨intConsistent_ofTrace_iff.mp h.1.writerFirst.2.1 a ha,
      no_external h a ha⟩, disjoint_writes h⟩
  · rintro ⟨ha, hp⟩
    have hd : (ofTrace l).Differentiated :=
      differentiated_ofTrace_iff.mpr (hp.imp fun h k _ hx hy =>
        h k (Txn.writes_of_lastWrite hx) (Txn.writes_of_lastWrite hy))
    refine ⟨⟨writerFirst_of_extReads_eq_nil hd ha, ?_⟩,
      fresh_of_extReads_eq_nil fun a h => (ha a h).2⟩
    intro p a he k hk
    exact Or.inr fun b hb hw =>
      (List.pairwise_append.mp (hp.sublist he.sublist)).2.2 b hb a List.mem_cons_self k hw hk

/-- At depth one an input without a blind overwrite is admissible exactly when
each external read returns the latest version before its arrival. -/
theorem updateStale_one_iff :
    updateStale 1 l ↔ noBlindOverwrite l ∧
      ∀ p a, p ++ [a] <+: l → ∀ kv ∈ a.txn.extReads,
        (versions p kv.1).head? = some kv.2 := by
  simp only [updateStale, Fresh, List.take_one, Option.mem_toList]

/-- Each input in `updateStale d` with `d ≤ 1` satisfies each isolation level. -/
theorem sat_small (I : Level) (hd : d ≤ 1) (hl : updateStale d l) : ofTrace l ⊨ I :=
  sat_of_fresh_one I hl.1.writerFirst.1 (hl.2.mono hd)

/-- At depth zero or one the checker with one state is correct for each level
on all of `updateStale d`. -/
theorem monitors_unit (I : Level) (hd : d ≤ 1) :
    (unitChecker κ ν).Monitors I (updateStale d) :=
  fun _ hl => ⟨fun _ => sat_small I hd hl, fun _ => rfl⟩

/-- At depth zero or one no continuation admissible under `updateStale d`
after both inputs gives different verdicts at level `I`. -/
theorem not_distinguishable_small (I : Level) (hd : d ≤ 1) (l r : List (Arrival κ ν)) :
    ¬ Distinguishable I (updateStale d) l r :=
  (monitors_unit I hd).not_distinguishable_of_run_eq rfl

/-- At depth zero or one, zero is the only bit lower bound on any class `P`
for all checkers correct at level `I` on `updateStale d`. -/
theorem needsBits_small_iff (I : Level) (hd : d ≤ 1) {P : List (Arrival κ ν) → Prop}
    {b : ℕ} : NeedsBits I (updateStale d) P b ↔ b = 0 :=
  ⟨fun h => Nat.eq_zero_of_le_zero (h _ (monitors_unit I hd) _ (usesBits_unit P)),
    fun h _ _ _ _ => h.symm ▸ Nat.zero_le _⟩

end IsolationMonitoring.SI.Front
