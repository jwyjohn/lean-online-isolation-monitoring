module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllOne
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Total length of edges on one key

Number the versions in order. An edge from rank `i` to rank `j` costs
`j-i`. Each session pays at most the rank of its current maximum. A read
can add an edge from the previous maximum to the version read. A write
can add one more edge to the new version. The paths in these edges
generate the full order.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.All

open History ManyKeys Relation

variable {g : Graph} {f : Version → ℕ} {d V S : ℕ} {l : List (Arrival ℕ ℕ)}

/-- The order contains a set of edges of total rank difference at most
`b`. Each pair in the order has a path in this set, possibly of length zero. -/
def Spans (f : Version → ℕ) (r : Order) (b : ℕ) :=
  ∃ E : Finset (Version × Version), (∀ e ∈ E, r e.1 e.2 = true) ∧
    (∀ x y, r x y = true → ReflTransGen (fun x y => (x,y) ∈ E) x y) ∧
    ∑ e ∈ E, (f e.2 - f e.1) ≤ b

private theorem Spans.weaken {r : Order} {a b : ℕ} (h : Spans f r a)
    (he : a ≤ b) : Spans f r b := by
  obtain ⟨E,sub,gen,cost⟩ := h
  exact ⟨E,sub,gen,cost.trans he⟩

private theorem Spans.join {r q : Order} {b v : ℕ} {A B : Finset Version}
    (h : Spans f r b) (old : ∀ x y, r x y = true → q x y = true)
    (mono : ∀ x y, r x y = true → f x ≤ f y)
    (top : A = ∅ ∨ ∃ z ∈ A, ∀ x ∈ A, r x z = true)
    (single : ∀ x ∈ B, ∀ y ∈ B, x = y)
    (edge : ∀ x ∈ A, ∀ y ∈ B, q x y = true)
    (bound : ∀ y ∈ B, f y ≤ v)
    (gen : ∀ R : Version → Version → Prop, (∀ x, R x x) →
      (∀ x y z, R x y → R y z → R x z) →
      (∀ x y, r x y = true → R x y) → (∀ x ∈ A, ∀ y ∈ B, R x y) →
      ∀ x y, q x y = true → R x y) :
    Spans f q (b+(v-A.sup f)) := by
  obtain ⟨E,sub,paths,cost⟩ := h
  have step (T : Finset (Version × Version)) (he : E ⊆ T)
      (ht : ∀ e ∈ T, q e.1 e.2 = true)
      (hc : ∑ e ∈ T, (f e.2 - f e.1) ≤ b+(v-A.sup f))
      (hp : ∀ x ∈ A, ∀ y ∈ B, ReflTransGen (fun x y => (x,y) ∈ T) x y) :
      Spans f q (b+(v-A.sup f)) :=
    ⟨T,ht,gen _ (fun _ => .refl) (fun _ _ _ => ReflTransGen.trans)
      (fun x y e => ReflTransGen.mono (fun _ _ h => he h) _ _ (paths x y e)) hp,hc⟩
  have sub' (e) (he : e ∈ E) := old _ _ (sub e he)
  have noEdge (hn : A = ∅ ∨ B = ∅) : Spans f q (b+(v-A.sup f)) := by
    apply step E (Finset.Subset.refl _) sub' (cost.trans (Nat.le_add_right _ _))
    rcases hn with h | h <;> simp [h]
  rcases top with h | ⟨x,hx,tx⟩
  · exact noEdge (.inl h)
  rcases Finset.eq_empty_or_nonempty B with h | ⟨y,hy⟩
  · exact noEdge (.inr h)
  have le : A.sup f ≤ f x := Finset.sup_le_iff.mpr fun a ha => mono _ _ (tx a ha)
  have he : E ⊆ insert (x,y) E := Finset.subset_insert _ _
  apply step _ he
  · intro e h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact edge x hx y hy
    exact sub' e h
  · by_cases h : (x,y) ∈ E
    · rw [Finset.insert_eq_of_mem h]; omega
    rw [Finset.sum_insert h,Nat.add_comm]
    have len : f y - f x ≤ v - A.sup f := by have := bound y hy; omega
    exact Nat.add_le_add cost len
  · intro a ha c hc
    obtain rfl := single y hy c hc
    exact (ReflTransGen.mono (fun _ _ h => he h) _ _ (paths a x (tx a ha))).tail
      (Finset.mem_insert_self _ _)

private theorem infer_edges {P : Finset Version} {r q : Order} {ys : List Version}
    (he : infer P r ys = some q)
    (refl : ∀ x ∈ P, r x x = true) (sub : ∀ x ∈ ys, x ∈ P)
    (key : ∀ x ∈ P, x.1 = 0) :
    (∀ x y, r x y = true → q x y = true) ∧
    ∀ a ∈ P, ∀ b ∈ ys, q a b = true := by
  induction ys generalizing r with
  | nil =>
    obtain rfl := Option.some.inj he
    simp
  | cons z ys ih =>
    rw [infer] at he
    split at he
    · contradiction
    have hz := sub z List.mem_cons_self
    obtain ⟨old,edge⟩ := ih he (fun x hx => extend_iff.mpr (.inl (refl x hx)))
      (fun x hx => sub x (List.mem_cons_of_mem _ hx))
    refine ⟨fun x y h => old _ _ (extend_iff.mpr (.inl h)),fun x hx y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | h
    · exact old _ _ (extend_iff.mpr (.inr ⟨hits_key.mpr
        ⟨x,hx,(key _ hx).trans (key _ hz).symm,refl x hx⟩,refl _ hz⟩))
    exact edge x hx y h

private theorem infer_gen {P : Finset Version} {r q : Order} {ys : List Version}
    (he : infer P r ys = some q) (R : Version → Version → Prop)
    (tr : ∀ x y z, R x y → R y z → R x z)
    (old : ∀ x y, r x y = true → R x y)
    (edge : ∀ a ∈ P, ∀ b ∈ ys, R a b) :
    ∀ x y, q x y = true → R x y := by
  induction ys generalizing r with
  | nil => obtain rfl := Option.some.inj he; exact old
  | cons z ys ih =>
    rw [infer] at he
    split at he
    · contradiction
    apply ih he _ (fun a ha b hb => edge a ha b (List.mem_cons_of_mem _ hb))
    intro x y h
    rcases extend_iff.mp h with h | ⟨h,hy⟩
    · exact old x y h
    obtain ⟨a,ha,_,hx⟩ := hits_key.mp h
    exact tr _ _ _ (old _ _ hx) (tr _ _ _ (edge _ ha z List.mem_cons_self) (old _ _ hy))

private def budget (S : ℕ) (f : Version → ℕ) (g : Graph) :=
  ∑ u : Fin S, (g.sess u.val).sup f

private theorem step_spans {H H' : History ℕ ℕ} {s : ℕ} {rs : List Version}
    {W : Finset Version} {q : Order} (hs : s < S)
    (one : ∀ x ∈ W, ∀ y ∈ W, x = y)
    (hg : Inv H g) (key : ∀ x ∈ g.vers, x.1 = 0) (top : Principal g (g.sess s))
    (hr : ∀ x ∈ rs, x ∈ g.vers) (he : infer (g.parents s rs) g.le rs = some q)
    (old : (∀ x y, g.le x y = true → f x ≤ f y) → Spans f g.le (budget S f g)) :
    let p := g.push s (g.parents s rs) W q
    Inv H' p → Acyclic (satRel H') →
    (∀ x y, p.le x y = true → f x ≤ f y) → Spans f p.le (budget S f p) := by
  let P := g.parents s rs
  intro p hp ha mono
  have sub : P ⊆ g.vers := by
    intro y hy
    rcases Finset.mem_union.mp hy with h | h
    · exact hg.sess_mem h
    obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp h
    exact (hg.past_mem h).2
  have reads (x) (hx : x ∈ rs) : x ∈ P := Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨x,List.mem_toFinset.mpr hx,hg.past_self (hr _ hx)⟩)
  obtain ⟨base,edge⟩ := infer_edges he (fun _ h => hg.refl (sub h)) reads
    (fun _ h => key _ (sub h))
  have keep (x y) (h : q x y = true) : p.le x y = true := addWriter_iff.mpr (.inl h)
  have single (x) (hx : x ∈ rs) (y) (hy : y ∈ rs) : x = y :=
    hp.rep.antisymm ha ((key _ (hr _ hx)).trans (key _ (hr _ hy)).symm)
      (keep _ _ (edge _ (reads x hx) _ hy)) (keep _ _ (edge _ (reads y hy) _ hx))
  have mon (x y) (h : q x y = true) := mono _ _ (keep x y h)
  have before (x y) (h : g.le x y = true) := mon _ _ (base x y h)
  have first : Spans f q (budget S f g + (P.sup f - (g.sess s).sup f)) := by
    apply (old before).join (B := rs.toFinset) base before top
    · simpa only [List.mem_toFinset] using single
    · exact fun x hx y hy => edge _ (Finset.mem_union_left _ hx) _ (List.mem_toFinset.mp hy)
    · exact fun y hy => Finset.le_sup (f := f) (reads y (List.mem_toFinset.mp hy))
    intro R _ tr prev add
    apply infer_gen he R tr prev
    intro x hx y hy
    rcases Finset.mem_union.mp hx with h | h
    · exact add _ h _ (List.mem_toFinset.mpr hy)
    obtain ⟨z,hz,h⟩ := Finset.mem_biUnion.mp h
    obtain rfl := single z (List.mem_toFinset.mp hz) y hy
    exact prev _ _ (hg.past_le h)
  have pt : P = ∅ ∨ ∃ z ∈ P, ∀ y ∈ P, q y z = true := by
    cases e : rs with
    | nil =>
      have eq : P = g.sess s := by simp [P,e,Graph.parents]
      rw [eq]
      rcases top with h | ⟨z,hz,t⟩
      · exact .inl h
      exact .inr ⟨z,hz,fun x hx => base _ _ (t _ hx)⟩
    | cons z zs =>
      have hz : z ∈ rs := by simp [e]
      exact .inr ⟨z,reads _ hz,fun y hy => edge _ hy _ hz⟩
  have mem (u : ℕ) (x : Version) (h : x ∈ if u = s then P ∪ W else g.sess u) :
      x ∈ p.sess u := by
    have hx : x ∈ p.vers := by
      split at h
      · exact Finset.union_subset_union sub (Finset.Subset.refl W) h
      exact Finset.mem_union_left _ (hg.sess_mem h)
    rw [show p.sess u = _ from Graph.sess_push _ _ _ _ _ _]
    exact Finset.mem_filter.mpr ⟨hx,x,h,rfl,hp.refl hx⟩
  have gain (x) (hx : x ∈ P ∪ W) : f x ≤ (p.sess s).sup f :=
    Finset.le_sup (f := f) (mem s x (by simpa using hx))
  have more (u) (x) (hx : x ∈ g.sess u) : f x ≤ (p.sess u).sup f := by
    apply Finset.le_sup (f := f) (mem u x _)
    split
    · subst u; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    exact hx
  have pay : budget S f g + ((p.sess s).sup f - (g.sess s).sup f) ≤ budget S f p := by
    let i : Fin S := ⟨s,hs⟩
    let a (u : Fin S) := (g.sess u.val).sup f
    let b (u : Fin S) := (p.sess u.val).sup f
    have le (u) : a u ≤ b u := Finset.sup_le_iff.mpr (more u.val)
    have rem : ∑ u ∈ Finset.univ.erase i, a u ≤ ∑ u ∈ Finset.univ.erase i, b u :=
      Finset.sum_le_sum fun u _ => le u
    change (∑ u, a u) + (b i - a i) ≤ ∑ u, b u
    rw [← Finset.add_sum_erase _ a (Finset.mem_univ i),
      ← Finset.add_sum_erase _ b (Finset.mem_univ i)]
    have := le i
    omega
  have lo : (g.sess s).sup f ≤ P.sup f :=
    Finset.sup_le_iff.mpr fun _ h => Finset.le_sup (f := f) (Finset.mem_union_left _ h)
  have hi : P.sup f ≤ (p.sess s).sup f :=
    Finset.sup_le_iff.mpr fun _ h => gain _ (Finset.mem_union_left _ h)
  suffices Spans f p.le
      (budget S f g + (P.sup f - (g.sess s).sup f) + ((p.sess s).sup f - P.sup f)) from
    this.weaken (by omega)
  apply first.join (B := W) keep mon pt
  · exact one
  · exact fun x hx y hy => addWriter_iff.mpr
      (.inr ⟨hy,.inr ⟨x,hx,base _ _ (hg.refl (sub hx))⟩⟩)
  · exact fun y hy => gain _ (Finset.mem_union_right _ hy)
  intro R refl tr prev add x y h
  rcases addWriter_iff.mp h with h | ⟨hy,hx | ⟨a,ha,hx⟩⟩
  · exact prev _ _ h
  · rw [one x hx y hy]; exact refl y
  exact tr _ _ _ (prev _ _ hx) (add _ ha _ hy)

private theorem spent (hw : Admissible.stale d l) (hn : NamesBelow S 1 V l)
    (he : checker.run l = some g) :
    (∀ x y, g.le x y = true → f x ≤ f y) → Spans f g.le (budget S f g) := by
  induction l using List.reverseRecOn generalizing g with
  | nil =>
    obtain rfl : Graph.empty = g := Option.some.inj he
    intro _
    exact ⟨∅,by simp,by simp [Graph.empty,Order.lookup],by simp⟩
  | append_singleton l a ih =>
    have hw' := hw.of_prefix (List.prefix_append l [a])
    have hn' := hn.of_prefix (List.prefix_append l [a])
    have hi := inv_run hw.1.noLateWriter he
    have ha := (sat_iff_acyclic (le_refl _)).mp ((run_spec hw.1).2 _ he).1
    cases hr : checker.run l with
    | none => rw [run_concat_of_none hr] at he; contradiction
    | some b =>
      rw [run_concat_of_some hr,Graph.step] at he
      obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp he
      have key (x) (hx : x ∈ b.vers) : x.1 = 0 := by
        obtain ⟨c,hc,ht⟩ := (vers_run hr _).mp hx
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hn'.of_lastWrite hc ht).1)
      have hm : a ∈ l ++ [a] := by simp
      have one : ∀ x ∈ a.txn.writes, ∀ y ∈ a.txn.writes, x = y := by
        intro x hx y hy
        have h := Txn.mem_writes.mp hx
        have t := Txn.mem_writes.mp hy
        have k : x.1 = y.1 := by
          have := (hn.of_lastWrite hm h).1
          have := (hn.of_lastWrite hm t).1
          omega
        rw [k] at h
        exact Prod.ext k (Option.some.inj (h.symm.trans t))
      exact step_spans (hn a hm).1 one (inv_run hw'.1.noLateWriter hr) key
        (session_max hw' hn' hr _) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
        hq (ih hw' hn' hr) hi ha

/-- Suppose the full checker succeeds on an input in `Admissible.stale d`
with `NamesBelow S 1 V`. If `f` respects its order and is at most `V` on
the versions, edges of total rank difference at most `S*V` generate the order. -/
theorem spans (hw : Admissible.stale d l) (hn : NamesBelow S 1 V l)
    (he : checker.run l = some g) (mono : ∀ x y, g.le x y = true → f x ≤ f y)
    (bound : ∀ x ∈ g.vers, f x ≤ V) : Spans f g.le (S*V) := by
  apply (spent hw hn he mono).weaken
  have hg := inv_run hw.1.noLateWriter he
  calc
    budget S f g ≤ ∑ _ : Fin S, V := Finset.sum_le_sum fun u _ =>
      Finset.sup_le_iff.mpr fun x hx => bound x (hg.sess_mem hx)
    _ = S*V := by simp

end IsolationMonitoring.Optimal.CC.Window.All
