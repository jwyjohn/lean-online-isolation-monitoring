module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllTargets

/-!
# Save the chosen reader sets

The first `m` sessions write sources and send signals for each target.
The next `m` sessions save their rows. Repeat this in `w` rounds.
The placement keeps all sources and saved rows among the last `n`
versions of their keys. The targets can expire.
`record` gives the target marks on every saved row.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Targets

open History ManyKeys Tags Staleness Bands Cuts

variable {B w m n : ℕ} (E : Layout w B m n) (F : Choices w B m)

/-- Reader `m+t` saves its row in the fourth group at the position of
writer `t` in the first group. -/
def saved (i : Fin w) (t : Fin m) : Version :=
  (3*(B*m)+(src E i t).1,(src E i t).2)

/-- Write all sources, send signals in order of decreasing reader count
and save each reader's row. -/
def period (i : Fin w) :=
  (List.finRange m).map (fun j => writeAt j.val (src E i j)) ++
    (order (F i)).flatMap (step i (F i)) ++
    (List.finRange m).map (fun t => writeAt (m+t.val) (saved E i t))

/-- Run `w` periods in the first `2*m` sessions. -/
def input := (List.finRange w).flatMap (period E F)

private def Written (i : Fin w) (y : Version) :=
  (∃ j, y = src E i j ∨ y = saved E i j) ∨
    ∃ p : Item B m, y = dst i p ∨ y = bell i p

private theorem bounds (i : Fin w) (j : Fin m) :
    (src E i j).1 < B*m ∧ (src E i j).2 < n :=
  ⟨(E (i,j)).1.isLt,(E (i,j)).2.isLt⟩

private theorem eq {i a : Fin w} {j b : Fin m}
    (hx : (src E i j).1 = (src E a b).1) (hy : (src E i j).2 = (src E a b).2) :
    i = a ∧ j = b :=
  Prod.mk.inj (E.injective (Prod.ext (Fin.ext hx) (Fin.ext hy)))

private theorem unique {i a : Fin w} {y : Version}
    (hi : Written E i y) (ha : Written E a y) : i = a := by
  rcases hi with ⟨j,rfl | rfl⟩ | ⟨p,rfl | rfl⟩ <;>
    rcases ha with ⟨t,he | he⟩ | ⟨u,he | he⟩
  all_goals first
    | exact (dst_inj he).1
    | exact (bell_inj he).1
    | exact (eq E (Prod.mk.inj he).1 (Prod.mk.inj he).2).1
    | exact (eq E (Nat.add_left_cancel (Prod.mk.inj he).1) (Prod.mk.inj he).2).1
    | have he' := congrArg Prod.fst he
      simp only [saved,dst,bell,src,source] at he'
      omega

private structure Stored (is : List (Fin w)) (g : Graph) : Prop where
  good : Good 2 (is.flatMap (period E F)) g
  bound : ∀ y ∈ g.vers, ∃ i ∈ is, Written E i y
  own : Own w B m g
  row : ∀ i ∈ is, ∀ t, src E i t ∈ g.vers ∧ saved E i t ∈ g.vers ∧ ∀ a,
    Hits g.le (g.past (saved E i t)) (src E i a.1) (some (dst i a).1) ↔
      t.val < (F i a).val

private theorem stored (is : List (Fin w)) (hn : is.Nodup) : ∃ g, Stored E F is g := by
  induction is using List.reverseRecOn with
  | nil =>
    refine ⟨Graph.empty,⟨⟨Admissible.writerFirst_nil,fresh_nil _⟩,rfl⟩,?_,?_,?_⟩ <;>
      simp [Graph.empty,Own]
  | append_singleton is i ih =>
    obtain ⟨g,h⟩ := ih (List.nodup_append'.mp hn).1
    have hi := (List.nodup_cons.mp (List.nodup_append_comm.mp hn)).1
    have fresh {y} (hy : Written E i y) : y ∉ g.vers := by
      intro hm
      obtain ⟨a,ha,he⟩ := h.bound y hm
      exact hi (unique E hy he ▸ ha)
    obtain ⟨p,hp,kp,vp,rp⟩ := Bands.put E i h.good (fun t => fresh (.inl ⟨t,.inl rfl⟩))
      (List.finRange m) (List.nodup_finRange m)
    have op : Own w B m p := by
      intro a u y hy he
      rcases (vp y).mp hy with hy | ⟨t,_,rfl⟩
      · exact kp.sess _ _ _ (h.own a u y hy he)
      · exact (((bounds E i t).1.trans_le (Nat.le_add_right _ _)).ne he).elim
    have absent {y} (hy : Written E i y) (hk : B*m ≤ y.1) : y ∉ p.vers := by
      rw [vp,or_iff_right (fresh hy)]
      rintro ⟨t,_,rfl⟩
      exact (bounds E i t).1.not_ge hk
    obtain ⟨b,hb,kb,vb,ob,rb⟩ := period_spec (E := E) (i := i) hp op
      (fun a => absent (.inr ⟨a,.inl rfl⟩) (by simp only [dst]; omega))
      (fun a => absent (.inr ⟨a,.inr rfl⟩) (Nat.le_add_right _ _)) (by simp [rp]) (F i)
    have hf (t) : saved E i t ∉ b.vers := by
      rw [vb,or_iff_right (absent (.inl ⟨t,.inr rfl⟩) (by simp only [saved]; omega))]
      rintro ⟨u,he | he⟩ <;> simp only [saved,dst,bell,Prod.mk.injEq] at he <;> omega
    have hinj : Function.Injective (saved E i) := by
      intro a t he
      exact (eq E (Nat.add_left_cancel (Prod.mk.inj he).1) (Prod.mk.inj he).2).2
    obtain ⟨c,hc,kc,vc,_,rc⟩ := Cuts.saved hb (3*(B*m)) (saved E i) hinj
      (fun _ => Nat.le_add_right _ _) hf (List.finRange m) (List.nodup_finRange m)
    have keep := (kp.trans kb).trans kc
    refine ⟨c,by simpa [period] using hc,?_,?_,?_⟩
    · intro y hy
      rw [vc,vb,vp] at hy
      rcases hy with ((hy | ⟨j,_,rfl⟩) | ⟨a,he⟩) | ⟨t,_,rfl⟩
      · obtain ⟨a,ha,he⟩ := h.bound _ hy
        exact ⟨a,List.mem_append_left _ ha,he⟩
      · exact ⟨i,by simp,.inl ⟨j,.inl rfl⟩⟩
      · exact ⟨i,by simp,.inr ⟨a,he⟩⟩
      · exact ⟨i,by simp,.inl ⟨t,.inr rfl⟩⟩
    · intro a u y hy he
      rcases (vc y).mp hy with hy | ⟨t,_,rfl⟩
      · exact kc.sess _ _ _ (ob a u y hy he)
      · simp only [saved,bell] at he; omega
    intro a ha t
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨h₁,h₂,h₃⟩ := h.row a ha t
      exact ⟨keep.sub h₁,keep.sub h₂,fun u => (keep.past _ h₂ _ _).trans (h₃ u)⟩
    obtain rfl := List.mem_singleton.mp ha
    obtain ⟨ht,he⟩ := rc t (by simp)
    refine ⟨kc.sub (kb.sub ((vp _).mpr (.inr ⟨t,by simp,rfl⟩))),ht,fun u => ?_⟩
    exact (he _ _ (by simp only [dst]; omega)).trans (rb u t)

/-- The input with `m` writers and `m` readers succeeds at depth two.
All sources and saved versions are among the last `n` versions of their keys.
Each saved row has the target mark from the corresponding source exactly
when the reader belongs to the prefix chosen for that target and writer. -/
theorem record :
    ∃ g, Good 2 (input E F) g ∧ ∀ i t,
      (src E i t).2 ∈ (versions (input E F) (src E i t).1).take n ∧
      (saved E i t).2 ∈ (versions (input E F) (saved E i t).1).take n ∧
      ∀ a, Hits g.le (g.past (saved E i t)) (src E i a.1) (some (dst i a).1) ↔
        t.val < (F i a).val := by
  obtain ⟨g,h⟩ := stored E F (List.finRange w) (List.nodup_finRange w)
  have fresh (x) (hx : x ∈ g.vers) (hk : x.1 < B*m ∨ 3*(B*m) ≤ x.1)
      (hv : x.2 < n) : x.2 ∈ (versions (input E F) x.1).take n := by
    apply source_fresh h.good.adm.1.1 ((⟨x.1,Nat.lt_succ_self _⟩ : Fin (x.1+1)),
      (⟨x.2,hv⟩ : Fin n))
    · intro v he
      obtain ⟨i,_,hi⟩ := h.bound (x.1,v) ((vers_run h.good.run _).mpr (mem_versions.mp he))
      rcases hi with ⟨j,he | he⟩ | ⟨a,he | he⟩ <;>
        simp only [saved,dst,bell,src,source,Prod.mk.injEq] at he <;> omega
    exact mem_versions.mpr ((vers_run h.good.run x).mp hx)
  refine ⟨g,h.good,fun i t => ?_⟩
  obtain ⟨hs,ht,he⟩ := h.row i (by simp) t
  exact ⟨fresh _ hs (.inl (bounds E i t).1) (bounds E i t).2,
    fresh _ ht (.inr (Nat.le_add_right _ _)) (bounds E i t).2,he⟩

end IsolationMonitoring.Optimal.CC.Window.Targets
