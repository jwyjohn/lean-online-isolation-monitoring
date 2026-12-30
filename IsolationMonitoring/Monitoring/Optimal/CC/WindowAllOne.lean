module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllLower

/-!
# A maximum version for each session on one key

On inputs with keys below one, each nonempty session frontier has a
maximum in the order of CC saturation. A write supplies this maximum.
For a read without a write, inference puts all earlier versions of the
frontier below the version of the read. `session_max` proves this property
for every successful run of the full checker on the bounded class.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.All

open History ManyKeys

variable {g : Graph} {d V S : ℕ} {l : List (Arrival ℕ ℕ)}

/-- The frontier is empty or contains a version above all its versions. -/
def Principal (g : Graph) (P : Finset Version) :=
  P = ∅ ∨ ∃ z ∈ P, ∀ y ∈ P, g.le y z = true

private theorem closed {H : History ℕ ℕ} {P : Finset Version} (hg : Inv H g)
    (hs : P ⊆ g.vers) (h : Principal g P) : Principal g (close g.vers g.le P) := by
  rcases h with rfl | ⟨z,hz,ht⟩
  · exact .inl (by simp [close])
  refine .inr ⟨z,Finset.mem_filter.mpr ⟨hs hz,z,hz,rfl,hg.refl (hs hz)⟩,fun y hy => ?_⟩
  obtain ⟨_,v,hv,_,he⟩ := Finset.mem_filter.mp hy
  exact hg.rep.trans he (ht v hv)

private theorem mono {P : Finset Version} {r q : Order} {ys : List Version}
    (he : infer P r ys = some q) {x y} (h : r x y = true) : q x y = true := by
  induction ys generalizing r with
  | nil => obtain rfl := Option.some.inj he; exact h
  | cons z ys ih =>
    rw [infer] at he
    split at he
    · contradiction
    · exact ih he (extend_iff.mpr (.inl h))

private theorem step {H : History ℕ ℕ} {s : ℕ} {q : Order} {W : Finset Version}
    {rs : List Version} (hg : Inv H g) (hk : ∀ x ∈ g.vers, x.1 = 0)
    (hr : ∀ x ∈ rs, x ∈ g.vers) (he : infer (g.parents s rs) g.le rs = some q)
    (old : ∀ u, Principal g (g.sess u)) (u : ℕ) :
    let P := g.parents s rs
    let p := g.push s P W q
    let R := if u = s then P ∪ W else g.sess u
    R ⊆ p.vers ∧ Principal p R := by
  let P := g.parents s rs
  let p := g.push s P W q
  have prev : g.sess u ⊆ p.vers ∧ Principal p (g.sess u) := by
    refine ⟨fun _ hy => Finset.mem_union_left _ (hg.sess_mem hy),?_⟩
    rcases old u with h | ⟨z,hz,ht⟩
    · exact .inl h
    exact .inr ⟨z,hz,fun y hy => addWriter_iff.mpr (.inl (mono he (ht y hy)))⟩
  by_cases e : u = s
  · subst u
    simp only [ite_true]
    have sub : P ⊆ g.vers := by
      intro y hy
      rcases Finset.mem_union.mp hy with h | h
      · exact hg.sess_mem h
      obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp h
      exact (hg.past_mem hx).2
    refine ⟨Finset.union_subset_union sub (Finset.Subset.refl _),?_⟩
    rcases Finset.eq_empty_or_nonempty W with rfl | ⟨z,hz⟩
    · rw [Finset.union_empty]
      cases rs with
      | nil => simpa [p,P,Graph.parents] using prev.2
      | cons x rs =>
        have hx := hr x List.mem_cons_self
        have hm : x ∈ P := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨x,by simp,hg.past_self hx⟩)
        rw [infer] at he
        split at he
        · contradiction
        refine .inr ⟨x,hm,fun y hy => addWriter_iff.mpr (.inl (mono he ?_))⟩
        exact extend_iff.mpr (.inr ⟨hits_key.mpr
          ⟨y,hy,(hk _ (sub hy)).trans (hk _ hx).symm,hg.refl (sub hy)⟩,hg.refl hx⟩)
    · refine .inr ⟨z,Finset.mem_union_right _ hz,fun y hy => addWriter_iff.mpr (.inr ⟨hz,?_⟩)⟩
      rcases Finset.mem_union.mp hy with hy | hy
      · exact .inr ⟨y,hy,mono he (hg.refl (sub hy))⟩
      · exact .inl hy
  · simpa only [ite_eq_right e] using prev

/-- After a successful run of the full CC checker on `Admissible.stale d`
with `NamesBelow S 1 V`, every nonempty session frontier has a maximum. -/
theorem session_max (hw : Admissible.stale d l) (hn : NamesBelow S 1 V l)
    (he : checker.run l = some g) (u : ℕ) : Principal g (g.sess u) := by
  induction l using List.reverseRecOn generalizing g u with
  | nil =>
    obtain rfl : Graph.empty = g := Option.some.inj he
    exact .inl (by simp [Graph.empty,Graph.sess,row])
  | append_singleton l a ih =>
    have hw' := hw.of_prefix (List.prefix_append l [a])
    have hn' := hn.of_prefix (List.prefix_append l [a])
    have hi := inv_run hw.1.noLateWriter he
    cases hr : checker.run l with
    | none => rw [run_concat_of_none hr] at he; contradiction
    | some b =>
      rw [run_concat_of_some hr,Graph.step] at he
      obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp he
      have key (x) (hx : x ∈ b.vers) : x.1 = 0 := by
        obtain ⟨c,hc,ht⟩ := (vers_run hr _).mp hx
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hn'.of_lastWrite hc ht).1)
      have hh := step (W := a.txn.writes) (inv_run hw'.1.noLateWriter hr) key
        (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2) hq
        (fun s => ih hw' hn' hr s) u
      rw [Graph.sess_push]
      exact closed hi hh.1 hh.2

end IsolationMonitoring.Optimal.CC.Window.All
