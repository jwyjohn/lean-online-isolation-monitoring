module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllSignal

/-!
# Order edges from a write followed by reads

Each reader of a new version adds its earlier frontier on that key to
the predecessors of the version. The writer and all readers then have
all these predecessors in their frontiers. Other sessions keep their
frontiers on this key. The order to earlier versions stays the same.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Layers

open History Staleness ManyKeys Tags OnlineChecker
open Txn (mem_writes writes)

variable {l : List (Arrival ℕ ℕ)} {g : Graph} {z : Version}

private theorem read (hg : Good 2 l g) (hz : z.2 ∈ (versions l z.1).take 2)
    (endz : ∀ y, g.le z y = true → y = z) (a : ℕ) :
    ∃ p, Good 2 (l ++ [Probes.read a z]) p ∧ p.vers = g.vers ∧
      (∀ y, p.le z y = true → y = z) ∧
      (∀ x y, y ≠ z → (p.le x y = true ↔ g.le x y = true)) ∧
      (∀ x : Version, x.1 = z.1 → (p.le x z = true ↔ g.le x z = true ∨ x ∈ g.sess a)) ∧
      ∀ u (x : Version), x.1 = z.1 →
        (x ∈ p.sess u ↔ x ∈ g.sess u ∨ (u = a ∨ z ∈ g.sess u) ∧ p.le x z = true) := by
  let P := g.sess a ∪ g.past z
  let p := g.push a P ∅ (extend g.le P z)
  have hv := (vers_run hg.run z).mpr (mem_versions.mp (List.mem_of_mem_take hz))
  have hn : conflict g.le P z = false := by
    rw [Bool.eq_false_iff,ne_eq,conflict,decide_eq_true_eq]
    exact fun ⟨y,_,_,hy,he⟩ => hy (endz _ he)
  have hp : Good 2 (l ++ [Probes.read a z]) p := by
    refine ⟨stale_append_read_iff.mpr ⟨hg.adm,hz⟩,?_⟩
    rw [run_concat_of_some hg.run]
    unfold P at hn
    simp [Graph.step,Graph.parents,infer,hv,hn,p,P]
    rfl
  have ho : p.le = extend g.le P z := addWriter_empty _ _
  have old (x y) (ne : y ≠ z) : p.le x y = true ↔ g.le x y = true := by
    rw [ho,extend_iff]
    exact or_iff_left (fun h => ne (endz _ h.2))
  refine ⟨p,hp,Finset.union_empty _,?_,old,?_,?_⟩
  · rw [ho]
    exact fun y h => endz y ((extend_iff.mp h).elim id And.right)
  · intro x hk
    rw [ho,extend_iff,hits_key]
    constructor
    · rintro (h | ⟨⟨y,hy,he,hr⟩,_⟩)
      · exact .inl h
      rcases Finset.mem_union.mp hy with h | h
      · exact .inr ((hg.live.inv.sess a).down hg.live.inv h (he.trans hk.symm) hr)
      · exact .inl (hg.live.inv.rep.trans hr (hg.live.inv.past_le h))
    · exact Or.imp_right fun h => ⟨⟨x,Finset.mem_union_left _ h,hk,
        hg.live.inv.refl (hg.live.inv.sess_mem h)⟩,hg.live.inv.refl hv⟩
  · intro u x hk
    let R := if u = a then P ∪ ∅ else g.sess u
    have row : p.sess u = close p.vers p.le R := Graph.sess_push _ _ _ _ _ _
    have sub {y} (h : y ∈ g.sess u) : y ∈ R := by
      by_cases hu : u = a
      · subst u; simp [R,P,h]
      · simp [R,hu,h]
    rw [row,close,Finset.mem_filter]
    constructor
    · rintro ⟨_,y,hy,he,hr⟩
      have fromRow (h : y ∈ g.sess u) :
          x ∈ g.sess u ∨ (u = a ∨ z ∈ g.sess u) ∧ p.le x z = true := by
        by_cases e : y = z
        · subst y; exact .inr ⟨.inr h,hr⟩
        exact .inl ((hg.live.inv.sess u).down hg.live.inv h he ((old x y e).mp hr))
      by_cases hu : u = a
      · subst u
        simp only [R,ite_true,Finset.union_empty,P,Finset.mem_union] at hy
        rcases hy with h | h
        · exact fromRow h
        refine .inr ⟨.inl rfl,hp.live.inv.rep.trans hr ?_⟩
        rw [ho,extend_iff]
        exact .inl (hg.live.inv.past_le h)
      · exact fromRow (by simpa [R,hu] using hy)
    · rintro (h | ⟨h,he⟩)
      · have hx : x ∈ p.vers := Finset.mem_union_left _ (hg.live.inv.sess_mem h)
        exact ⟨hx,x,sub h,rfl,hp.live.inv.refl hx⟩
      refine ⟨(hp.live.inv.le_mem he).1,z,?_,hk.symm,he⟩
      rcases h with rfl | h
      · simp [R,P,hg.live.inv.past_self hv]
      exact sub h

/-- Assume a successful run at depth two and a fresh version `z` on the only key.
Session `s` writes `z`, then the sessions in `rs` read it. The run succeeds.
Only `z` is new. The order to each other version stays the same. The predecessors
of `z` on its key are itself and the earlier frontiers of the participants.
Each participant gains these predecessors. Other sessions keep their frontiers
on this key. -/
theorem send (hg : Good 2 l g) (hz : z ∉ g.vers) (hk : ∀ y ∈ g.vers, y.1 = z.1)
    (s : ℕ) (rs : List ℕ) :
    ∃ q, Good 2 (l ++ Cuts.send s z rs) q ∧ q.vers = g.vers ∪ {z} ∧
      (∀ x y, y ≠ z → (q.le x y = true ↔ g.le x y = true)) ∧
      (∀ x : Version, x.1 = z.1 →
        (q.le x z = true ↔ x = z ∨ x ∈ g.sess s ∨
          ∃ u ∈ rs, x ∈ g.sess u)) ∧
      ∀ u (x : Version), x.1 = z.1 →
        (x ∈ q.sess u ↔ x ∈ g.sess u ∨ (u = s ∨ u ∈ rs) ∧ q.le x z = true) := by
  suffices ∃ q, Good 2 (l ++ Cuts.send s z rs) q ∧ q.vers = g.vers ∪ {z} ∧
      (∀ y, q.le z y = true → y = z) ∧
        z.2 ∈ (versions (l ++ Cuts.send s z rs) z.1).take 2 ∧
      (∀ x y, y ≠ z → (q.le x y = true ↔ g.le x y = true)) ∧
      (∀ x : Version, x.1 = z.1 →
        (q.le x z = true ↔ x = z ∨ x ∈ g.sess s ∨
          ∃ u ∈ rs, x ∈ g.sess u)) ∧
      ∀ u (x : Version), x.1 = z.1 →
        (x ∈ q.sess u ↔ x ∈ g.sess u ∨ (u = s ∨ u ∈ rs) ∧ q.le x z = true) by
    obtain ⟨q,hq,ev,_,_,h⟩ := this
    exact ⟨q,hq,ev,h⟩
  induction rs using List.reverseRecOn with
  | nil =>
    let p := g.push s (g.sess s) {z} g.le
    have hp := hg.write s hz
    have old (x y) (ne : y ≠ z) : p.le x y = true ↔ g.le x y = true := by
      change addWriter g.le (g.sess s) {z} x y = true ↔ _
      rw [addWriter_iff]
      simp [ne]
    refine ⟨p,hp,rfl,?_,?_,old,?_,?_⟩
    · intro y e
      exact Finset.mem_singleton.mp ((addWriter_iff.mp e).resolve_left
        (fun h => hz (hg.live.inv.le_mem h).1)).1
    · change z.2 ∈ (versions (l ++ [writeAt s z]) z.1).take 2
      rw [versions_concat,mem_writes.mp (show z ∈ writes (writeAt s z).txn by simp)]
      simp
    · intro x he
      change addWriter g.le (g.sess s) {z} x z = true ↔ _
      rw [addWriter_iff]
      simp only [Finset.mem_singleton,true_and,List.not_mem_nil,false_and,exists_false,
        or_false]
      refine ⟨?_,fun h => .inr (h.imp_right fun e =>
        ⟨x,e,hg.live.inv.refl (hg.live.inv.sess_mem e)⟩)⟩
      rintro (h | h | ⟨y,hy,hr⟩)
      · exact (hz (hg.live.inv.le_mem h).2).elim
      · exact .inl h
      exact .inr ((hg.live.inv.sess s).down hg.live.inv hy
        ((hk _ (hg.live.inv.sess_mem hy)).trans he.symm) hr)
    · intro u x he
      have row : p.sess u = close p.vers p.le (if u = s then g.sess s ∪ {z} else g.sess u) :=
        Graph.sess_push _ _ _ _ _ _
      rw [row,close,Finset.mem_filter]
      constructor
      · rintro ⟨_,y,hy,hyx,hr⟩
        have e : y ∈ g.sess u ∨ u = s ∧ y = z := by
          split at hy
          · subst u; simpa [or_comm] using hy
          · exact .inl hy
        rcases e with h | ⟨h,rfl⟩
        · have hn : y ≠ z := fun e => hz (e ▸ hg.live.inv.sess_mem h)
          exact .inl ((hg.live.inv.sess u).down hg.live.inv h hyx ((old _ _ hn).mp hr))
        exact .inr ⟨.inl h,hr⟩
      · rintro (h | ⟨h,hr⟩)
        · have hx : x ∈ p.vers := Finset.mem_union_left _ (hg.live.inv.sess_mem h)
          refine ⟨hx,x,?_,rfl,hp.live.inv.refl hx⟩
          split
          · subst u; exact Finset.mem_union_left _ h
          exact h
        simp only [List.not_mem_nil,or_false] at h
        exact ⟨(hp.live.inv.le_mem hr).1,z,by simp [h],he.symm,hr⟩
  | append_singleton rs a ih =>
    obtain ⟨p,hp,ev,ep,hv,old,edge,row⟩ := ih
    obtain ⟨q,hq,ev',eq,old',edge',row'⟩ := read hp hv ep a
    rw [show Cuts.send s z (rs ++ [a]) = Cuts.send s z rs ++ [Probes.read a z] by
      simp [Cuts.send],← List.append_assoc]
    refine ⟨q,hq,ev'.trans ev,eq,by rw [versions_concat]; exact hv,
      fun x y ne => (old' x y ne).trans (old x y ne),?_,?_⟩
    · intro x he
      rw [edge' _ he,row _ _ he,edge _ he]
      simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,
        exists_eq_left]
      grind only
    · intro u x he
      have hn : z ∉ g.sess u := fun h => hz (hg.live.inv.sess_mem h)
      have hr : p.le z z = true := (edge z rfl).mpr (.inl rfl)
      rw [row' _ _ he,row _ _ he,row _ _ rfl,edge' _ he,List.mem_append,List.mem_singleton]
      tauto

end IsolationMonitoring.Optimal.CC.Window.Layers
