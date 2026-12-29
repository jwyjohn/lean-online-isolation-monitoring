module

public import IsolationMonitoring.Monitoring.Optimal.SI.GraphForm

/-!
# Snapshot Isolation and Serializability with one key

The two levels agree on each history with one key. A serial order can keep the order of the
writers in a commit order for Snapshot Isolation. The axiom Conflict puts each update before
the other later writers. For a reader that does not write, the axiom Prefix puts each of its
predecessors before these writers. Thus we can put the reader before these writers too.

* `History.sat_si_iff_ser_oneKey` gives the equivalence for a history.
* `Chain.siIffSerOneKey` gives it for inputs without a late writer.
-/

@[expose] public section

namespace IsolationMonitoring

open Relation History

namespace Chain

variable {τ : Type*} {co base extra : τ → τ → Prop}

/-- Each base edge follows the order, also when one extra edge follows it.
Two extra edges cannot occur in sequence. Thus the union has no cycle. -/
private theorem acyclic_extra [IsStrictTotalOrder τ co]
    (hb : base ≤ co) (hp : ∀ x y z, base x y → extra y z → co x z)
    (hn : ∀ x y z, extra x y → ¬ extra y z) : Acyclic (base ⊔ extra) := by
  have path : ∀ x y z, base x y → ReflTransGen (base ⊔ extra) y z →
      co x z ∧ ∀ w, extra z w → co x w := by
    intro x y z hxy hyz
    induction hyz with
    | refl => exact ⟨hb _ _ hxy, fun w => hp _ _ w hxy⟩
    | tail _ huv ih =>
      rcases huv with h | h
      · exact ⟨IsTrans.trans _ _ _ ih.1 (hb _ _ h),
          fun w hw => IsTrans.trans _ _ _ ih.1 (hp _ _ _ h hw)⟩
      · exact ⟨ih.2 _ h, fun w hw => absurd hw (hn _ _ w h)⟩
  refine acyclic_iff.mpr fun x hx => ?_
  obtain ⟨y, hxy, hyx⟩ := TransGen.head'_iff.mp hx
  rcases hxy with h | h
  · exact Std.Irrefl.irrefl x (path x y x h hyx).1
  rcases reflTransGen_iff_eq_or_transGen.mp hyx with rfl | h'
  · exact hn _ _ _ h h
  obtain ⟨z, hyz, hzx⟩ := TransGen.head'_iff.mp h'
  exact Std.Irrefl.irrefl y ((path y z x (hyz.resolve_right (hn _ _ _ h)) hzx).2 y h)

end Chain

variable {ν : Type} [DecidableEq ν]

/-- With one key, Snapshot Isolation and Serializability are the same level.
The proof keeps the order of the writers. -/
theorem History.sat_si_iff_ser_oneKey (H : History Unit ν) : H ⊨ .si ↔ H ⊨ .ser := by
  refine ⟨?_, si_of_ser⟩
  rintro ⟨co, hco⟩
  have := hco.strictTotal
  let A := H.toAbs
  let base := fun x y => A.rel x y ∨ (A.Writes x () ∧ A.Writes y () ∧ co x y)
  let extra := fun x y => ¬ A.Writes x () ∧ A.Writes y () ∧
    ∃ p, A.wrK () p x ∧ co p y
  have hb : base ≤ co := fun x y h => h.elim (hco.rel_le _ _) fun h => h.2.2
  have hp : ∀ x y z, base x y → extra y z → co x z := by
    rintro x y z hxy ⟨hy, hz, p, hr, hpz⟩
    have hrel := hxy.resolve_right fun h => hy h.2.1
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
    by_contra hn
    have hzx : ReflTransGen co z x := by
      by_cases h : co z x
      · exact .single h
      · rw [Std.Trichotomous.trichotomous (r := co) z x h hn]
    have hne : z ≠ p := fun e => Std.Irrefl.irrefl p (e ▸ hpz : co p p)
    have hzp := hco.ax y j () p z hj hne hz (Or.inl ⟨x, hzx, hrel⟩)
    exact Std.Irrefl.irrefl z (IsTrans.trans _ _ _ hzp hpz)
  have hac := Chain.acyclic_extra hb hp fun _ _ _ h h' => h'.1 h.2.1
  obtain ⟨c, hc, hle⟩ := Acyclic.exists_strictTotalOrder hac
  refine ⟨c, hc, fun _ _ h => hle _ _ (Or.inl (Or.inl h)), ?_⟩
  rintro t j ⟨⟩ p w hj hne hw hwt
  change c w t at hwt
  have hr : A.wrK () p t := List.mem_of_getElem? hj
  have hwp : co w p := by
    by_contra hn
    have hpw : co p w := by
      by_contra h
      exact hne (Std.Trichotomous.trichotomous (r := co) w p hn h)
    have htw : c t w := by
      by_cases ht : A.Writes t ()
      · refine hle _ _ (Or.inl (Or.inr ⟨ht, hw, ?_⟩))
        by_contra h
        have hw' : co w t := by
          by_contra h'
          have e := Std.Trichotomous.trichotomous (r := co) w t h' h
          exact Std.Irrefl.irrefl t (e ▸ hwt : c t t)
        exact hn (hco.ax t j () p w hj hne hw (Or.inr ⟨w, (), .refl, hw', hw, ht⟩))
      · exact hle _ _ (Or.inr ⟨ht, hw, p, hr, hpw⟩)
    exact Std.Irrefl.irrefl w (IsTrans.trans _ _ _ hwt htw)
  exact hle _ _ (Or.inl (Or.inr ⟨hw, toAbs_writes_of_wrK hr, hwp⟩))

/-- With one key, Snapshot Isolation and Serializability agree on each input without
a late writer. -/
theorem Chain.siIffSerOneKey (l : List (Arrival Unit ν)) (_h : Admissible.noLateWriter l) :
    ofTrace l ⊨ .si ↔ ofTrace l ⊨ .ser :=
  sat_si_iff_ser_oneKey _

end IsolationMonitoring
