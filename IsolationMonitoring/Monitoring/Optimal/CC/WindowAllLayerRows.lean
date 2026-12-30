module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllLayers
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllBands

/-!
# Independent choices of order on one key

Each round has two lists of writes. Each pair of indices has a session
that reads the first version and can read the second version. Only this
session can connect the two writers in this round. Later rounds preserve
the order between all earlier versions.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Layers

open History Staleness ManyKeys Tags

variable {w m : ℕ}

private def Uses (s : Fin m → ℕ) (rs : Fin m → List ℕ) (i : Fin m) (u : ℕ) :=
  u = s i ∨ u ∈ rs i

private theorem block {l : List (Arrival ℕ ℕ)} {g : Graph}
    (hg : Good 2 l g) (hk : ∀ y ∈ g.vers, y.1 = 0)
    (z : Fin m → Version) (key : ∀ i, (z i).1 = 0)
    (inj : Function.Injective z) (fresh : ∀ i, z i ∉ g.vers)
    (s : Fin m → ℕ) (rs : Fin m → List ℕ)
    (dis : ∀ i j u, Uses s rs i u → Uses s rs j u → i = j)
    (is : List (Fin m)) (hn : is.Nodup) :
    ∃ q, Good 2 (l ++ is.flatMap fun i => Cuts.send (s i) (z i) (rs i)) q ∧
      (∀ y, y ∈ q.vers ↔ y ∈ g.vers ∨ ∃ i ∈ is, y = z i) ∧
      (∀ x y, y ∈ g.vers → (q.le x y = true ↔ g.le x y = true)) ∧
      (∀ i ∈ is, ∀ x : Version, x.1 = 0 →
        (q.le x (z i) = true ↔ x = z i ∨ ∃ u, Uses s rs i u ∧ x ∈ g.sess u)) ∧
      ∀ u (x : Version), x.1 = 0 →
        (x ∈ q.sess u ↔ x ∈ g.sess u ∨
          ∃ i ∈ is, Uses s rs i u ∧ q.le x (z i) = true) := by
  induction is using List.reverseRecOn with
  | nil => exact ⟨g,by simpa using hg,by simp,by simp,by simp,by simp⟩
  | append_singleton is i ih =>
    obtain ⟨p,hp,vp,op,ep,rp⟩ := ih (List.nodup_append'.mp hn).1
    have hi : i ∉ is := (List.nodup_cons.mp (List.nodup_append_comm.mp hn)).1
    have hz : z i ∉ p.vers := by
      rw [vp,or_iff_right (fresh i)]
      rintro ⟨j,hj,e⟩
      exact hi (inj e ▸ hj)
    have kp (y) (hy : y ∈ p.vers) : y.1 = (z i).1 := by
      rw [key]
      rcases (vp y).mp hy with h | ⟨j,_,rfl⟩
      · exact hk y h
      exact key j
    obtain ⟨q,hq,vq,oq,eq,rq⟩ := send hp hz kp (s i) (rs i)
    rw [List.flatMap_append,List.flatMap_singleton,← List.append_assoc]
    refine ⟨q,hq,?_,fun x y h => (oq x y (fun e => fresh i (e ▸ h))).trans (op x y h),?_,?_⟩
    · intro y
      simp only [vq,Finset.mem_union,Finset.mem_singleton,vp,List.mem_append,
        List.mem_singleton,or_and_right,exists_or,exists_eq_left,or_assoc]
    · intro j hj x hx
      rcases List.mem_append.mp hj with h | h
      · exact (oq x _ (fun e => hi (inj e ▸ h))).trans (ep j h x hx)
      obtain rfl := List.mem_singleton.mp h
      have same (u) (hu : Uses s rs j u) : x ∈ p.sess u ↔ x ∈ g.sess u := by
        rw [rp u x hx]
        apply or_iff_left
        rintro ⟨k,hk,he,_⟩
        exact hi (dis k j u he hu ▸ hk)
      rw [eq x (hx.trans (key j).symm)]
      apply or_congr_right
      constructor
      · rintro (h | ⟨u,hu,h⟩)
        · exact ⟨s j,.inl rfl,(same _ (.inl rfl)).mp h⟩
        exact ⟨u,.inr hu,(same _ (.inr hu)).mp h⟩
      rintro ⟨u,hu,h⟩
      have he := (same _ hu).mpr h
      rcases hu with rfl | hu
      · exact .inl he
      exact .inr ⟨_,hu,he⟩
    · intro u x hx
      rw [rq _ _ (hx.trans (key i).symm),rp u x hx]
      simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,
        exists_eq_left,or_assoc]
      apply or_congr_right
      rw [← or_and_right]
      apply or_congr_left
      exact exists_congr fun j => and_congr_right fun hj => and_congr_right fun _ =>
        (oq _ _ fun e => hi (inj e ▸ hj)).symm

/-- The source of row `i` in round `r` uses key zero and a value below `w*m`. -/
def src (r : Fin w) (i : Fin m) : Version := (0,(finProdFinEquiv (r,i)).val)

/-- The target of column `j` in round `r` uses key zero and a value from
`w*m` to `2*(w*m)-1`. -/
def dst (r : Fin w) (j : Fin m) : Version := (0,w*m+(finProdFinEquiv (r,j)).val)

/-- The reader for row `i` and column `j` uses a session in the block of
`m*m` sessions that starts at `2*m`. -/
def link (i j : Fin m) := 2*m+(finProdFinEquiv (i,j)).val

/-- All readers of row `i` read its source. -/
def sources (i : Fin m) := (List.finRange m).map (link i)

/-- In round `r`, the readers of column `j` with a true bit read its target. -/
def targets (F : Bands.Matrix w m) (r : Fin w) (j : Fin m) :=
  ((List.finRange m).filter fun i => F (r,i,j)).map fun i => link i j

/-- In round `r`, the first `m` sessions write the sources. The next `m`
write the targets. Sessions `link i j` read the sources and selected targets. -/
def period (F : Bands.Matrix w m) (r : Fin w) :=
  ((List.finRange m).flatMap fun i => Cuts.send i.val (src r i) (sources i)) ++
  ((List.finRange m).flatMap fun j => Cuts.send (m+j.val) (dst r j) (targets F r j))

/-- The `w` rounds encode `w*(m*m)` bits on key zero with `2*m+m*m` sessions. -/
def input (F : Bands.Matrix w m) := (List.finRange w).flatMap (period F)

private theorem pair {i j a b : Fin m} (he : link i j = link a b) : i = a ∧ j = b :=
  Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel he)))

private theorem apart (r t : Fin w) (i j : Fin m) : src r i ≠ dst t j := by
  intro e
  exact ((finProdFinEquiv (r,i)).isLt.trans_le
    (Nat.le_add_right (w*m) (finProdFinEquiv (t,j)).val)).ne (Prod.mk.inj e).2

private theorem row_dis (i j : Fin m) (u) (h : Uses Fin.val sources i u)
    (e : Uses Fin.val sources j u) : i = j := by
  simp only [Uses,sources,List.mem_map,List.mem_finRange,true_and] at h e
  rcases h with rfl | ⟨a,rfl⟩ <;> rcases e with he | ⟨b,he⟩
  · exact Fin.ext he
  · unfold link at he; omega
  · unfold link at he; omega
  exact (pair he).1.symm

private theorem col_dis (F : Bands.Matrix w m) (r : Fin w) (i j : Fin m) (u)
    (h : Uses (fun i => m+i.val) (targets F r) i u)
    (e : Uses (fun i => m+i.val) (targets F r) j u) : i = j := by
  simp only [Uses,targets,List.mem_map,List.mem_filter,List.mem_finRange,true_and] at h e
  rcases h with rfl | ⟨a,_,rfl⟩ <;> rcases e with he | ⟨b,_,he⟩
  · exact Fin.ext (Nat.add_left_cancel he)
  · unfold link at he; omega
  · unfold link at he; omega
  exact (pair he).2.symm

private theorem common (F : Bands.Matrix w m) (r : Fin w) (i j : Fin m) :
    (∃ u, Uses (fun j => m+j.val) (targets F r) j u ∧ Uses Fin.val sources i u) ↔
      F (r,i,j) = true := by
  simp only [Uses,sources,targets,List.mem_map,List.mem_filter,List.mem_finRange,true_and]
  constructor
  · rintro ⟨u,rfl | ⟨a,h,rfl⟩,he | ⟨b,he⟩⟩
    · omega
    · unfold link at he; omega
    · unfold link at he; omega
    exact (pair he).1.symm ▸ h
  exact fun h => ⟨link i j,.inr ⟨i,h,rfl⟩,.inr ⟨j,rfl⟩⟩

private theorem src_eq {r t : Fin w} {i j : Fin m} (e : src r i = src t j) :
    r = t ∧ i = j := Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (Prod.mk.inj e).2))

private theorem dst_eq {r t : Fin w} {i j : Fin m} (e : dst r i = dst t j) :
    r = t ∧ i = j :=
  Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel (Prod.mk.inj e).2)))

private theorem stored (F : Bands.Matrix w m) (is : List (Fin w)) (hn : is.Nodup) :
    ∃ g, Good 2 (is.flatMap (period F)) g ∧
      (∀ y ∈ g.vers, ∃ r ∈ is, ∃ i : Fin m, y = src r i ∨ y = dst r i) ∧
      ∀ r ∈ is, ∀ i j, src r i ∈ g.vers ∧ dst r j ∈ g.vers ∧
        (g.le (src r i) (dst r j) = true ↔ F (r,i,j) = true) := by
  induction is using List.reverseRecOn with
  | nil =>
    refine ⟨Graph.empty,⟨⟨Admissible.writerFirst_nil,fresh_nil _⟩,rfl⟩,?_,?_⟩ <;>
      simp [Graph.empty]
  | append_singleton is r ih =>
    obtain ⟨g,hg,vg,rg⟩ := ih (List.nodup_append'.mp hn).1
    have hr : r ∉ is := (List.nodup_cons.mp (List.nodup_append_comm.mp hn)).1
    have kg : ∀ y ∈ g.vers, y.1 = 0 := by
      intro y hy
      obtain ⟨_,_,_,rfl | rfl⟩ := vg y hy <;> rfl
    have fs (i : Fin m) : src r i ∉ g.vers := by
      intro hy
      obtain ⟨a,ha,b,h | h⟩ := vg _ hy
      · exact hr ((src_eq h).1 ▸ ha)
      exact apart r a i b h
    obtain ⟨p,hp,vp,op,ep,rp⟩ := block hg kg (src r) (fun _ => rfl)
      (fun _ _ h => (src_eq h).2) fs _ _ row_dis (List.finRange m) (List.nodup_finRange m)
    have kp : ∀ y ∈ p.vers, y.1 = 0 := by
      intro y hy
      rcases (vp y).mp hy with h | ⟨_,_,rfl⟩
      · exact kg y h
      rfl
    have ft (j : Fin m) : dst r j ∉ p.vers := by
      intro hy
      rcases (vp _).mp hy with h | ⟨i,_,he⟩
      · obtain ⟨a,ha,b,h | h⟩ := vg _ h
        · exact apart a r b j h.symm
        exact hr ((dst_eq h).1 ▸ ha)
      exact apart r r i j he.symm
    have row (i : Fin m) (u) : src r i ∈ p.sess u ↔ Uses Fin.val sources i u := by
      rw [rp _ _ rfl,or_iff_right (fun h => fs i (hg.live.inv.sess_mem h))]
      constructor
      · rintro ⟨j,hj,h,e⟩
        rcases (ep _ hj _ rfl).mp e with e | ⟨v,_,hv⟩
        · exact (src_eq e).2.symm ▸ h
        exact (fs i (hg.live.inv.sess_mem hv)).elim
      exact fun h => ⟨i,by simp,h,(ep i (by simp) _ rfl).mpr (.inl rfl)⟩
    obtain ⟨q,hq,vq,oq,eq,_⟩ := block hp kp (dst r) (fun _ => rfl)
      (fun _ _ h => (dst_eq h).2) ft _ _ (col_dis F r) (List.finRange m)
      (List.nodup_finRange m)
    rw [List.flatMap_append,List.flatMap_singleton,period,← List.append_assoc]
    refine ⟨q,hq,?_,?_⟩
    · intro y hy
      rw [vq,vp] at hy
      rcases hy with (hy | ⟨i,_,h⟩) | ⟨i,_,h⟩
      · obtain ⟨a,ha,h⟩ := vg y hy
        exact ⟨a,List.mem_append_left _ ha,h⟩
      · exact ⟨r,by simp,i,.inl h⟩
      exact ⟨r,by simp,i,.inr h⟩
    intro a ha i j
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨hx,hy,he⟩ := rg a h i j
      have hp' := (vp _).mpr (.inl hy)
      exact ⟨(vq _).mpr (.inl ((vp _).mpr (.inl hx))),(vq _).mpr (.inl hp'),
        (oq _ _ hp').trans ((op _ _ hy).trans he)⟩
    obtain rfl := List.mem_singleton.mp h
    refine ⟨(vq _).mpr (.inl ((vp _).mpr (.inr ⟨i,by simp,rfl⟩))),
      (vq _).mpr (.inr ⟨j,by simp,rfl⟩),?_⟩
    rw [eq j (by simp) _ rfl,or_iff_right (apart _ _ _ _)]
    simp only [row,common]

/-- All `w` rounds on key zero with `2*m+m*m` sessions succeed at depth two.
All sources and targets occur. The order from a source to a target of the
same round holds exactly for a true bit. -/
theorem record (F : Bands.Matrix w m) :
    ∃ g, Good 2 (input F) g ∧ ∀ r i j, src r i ∈ g.vers ∧ dst r j ∈ g.vers ∧
      (g.le (src r i) (dst r j) = true ↔ F (r,i,j) = true) := by
  obtain ⟨g,hg,_,h⟩ := stored F _ (List.nodup_finRange w)
  exact ⟨g,hg,fun r => h r (by simp)⟩

end IsolationMonitoring.Optimal.CC.Window.Layers
