module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowAllReaders

/-!
# Preserve a reader's choices in a version row

In each block of `5*m` keys, the same `m` writers and `m` readers can run
several periods. At the end of each period each reader writes a version.
Its row keeps the marks for that period even after later signals.
`stored` gives these rows for any list of distinct block and round indices
when the number of signals per writer is at most `m`.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Cuts

open History ManyKeys Tags Staleness

variable {B w m q : ℕ} {g : Graph} {l : List (Arrival ℕ ℕ)}

/-- A block of keys and a round within that block. -/
abbrev Round (B w : ℕ) := Fin B × Fin w

/-- Each block uses `5*m` consecutive keys. The round supplies the value offset. -/
def offset (m : ℕ) (i : Round B w) : Offset := (i.1.val*(5*m),i.2.val)

/-- Session `m+t` saves its marks on a version in the last group of keys. -/
def save (i : Round B w) (t : Fin m) : Version :=
  ((offset m i).1+4*m+t.val,i.2.val)

/-- Run a period with writers below `m` and readers from `m` to `2*m-1`.
Then each reader writes its own version. -/
def runRound (i : Round B w) (F : Choice m m q) :=
  period (offset m i) F ++ (List.finRange m).map fun t => writeAt (m+t.val) (save i t)

/-- One table of prefix choices per block and round. -/
abbrev Tables (B w m q : ℕ) := Round B w → Choice m m q

/-- Repeat the periods in the specified order with the same `2*m` sessions. -/
def rounds (F : Tables B w m q) (is : List (Round B w)) :=
  is.flatMap fun i => runRound i (F i)

/-- After a successful run at depth two, sessions `m+t` for distinct indices
`t` in `ts` write distinct new versions `f t` on keys at least `a`.
The run still succeeds and preserves the old rows. These are the only new
versions. Keys below `a` keep their session marks, which the new rows record. -/
theorem saved (hg : Good 2 l g) (a : ℕ) (f : Fin m → Version)
    (hinj : Function.Injective f) (hkey : ∀ t, a ≤ (f t).1)
    (hf : ∀ t, f t ∉ g.vers) (ts : List (Fin m)) (hn : ts.Nodup) :
    ∃ p, Good 2 (l ++ ts.map fun t => writeAt (m+t.val) (f t)) p ∧ Keeps g p ∧
      (∀ y, y ∈ p.vers ↔ y ∈ g.vers ∨ ∃ t ∈ ts, y = f t) ∧
      (∀ u x k, k < a → (Has p u x k ↔ Has g u x k)) ∧
      ∀ t ∈ ts, f t ∈ p.vers ∧ ∀ x k, k < a →
        (Hits p.le (p.past (f t)) x (some k) ↔ Has g (m+t.val) x k) := by
  induction ts using List.reverseRecOn with
  | nil => exact ⟨g,by simpa using hg,Keeps.refl _,by simp,by simp,by simp⟩
  | append_singleton ts t ih =>
    obtain ⟨p,hp,keep,hv,hs,ht⟩ := ih (List.nodup_append'.mp hn).1
    have hn' := (List.nodup_cons.mp (List.nodup_append_comm.mp hn)).1
    have ha : f t ∉ p.vers := by
      rw [hv,or_iff_right (hf t)]
      rintro ⟨a,hm,he⟩
      have e : t = a := hinj he
      exact hn' (e ▸ hm)
    obtain ⟨b,hb,ev,kb,rb⟩ := send_marks hp ha (m+t.val) [] (by simp)
    have row (u x k) (hk : k < a) : Has b u x k ↔ Has g u x k := by
      have ne : (f t).1 ≠ k := (hk.trans_le (hkey t)).ne'
      rw [rb,← hs u x k hk]
      simp [ne]
      grind
    rw [List.map_append,List.map_singleton,← List.append_assoc]
    refine ⟨b,hb,keep.trans kb,?_,row,?_⟩
    · simp [ev,hv,or_and_right,exists_or,or_left_comm,or_comm]
    intro a hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨h₁,h₂⟩ := ht a hm
      exact ⟨kb.sub h₁,fun x k hk => (kb.past _ h₁ x k).trans (h₂ x k hk)⟩
    obtain rfl := List.mem_singleton.mp hm
    refine ⟨by rw [ev]; simp,fun x k hk => ?_⟩
    have eq : b.past (f a) = b.sess (m+a.val) := by
      obtain rfl := Option.some.inj (hb.run.symm.trans (hp.write (m+a.val) ha).run)
      simp [Graph.past_push,Graph.sess_push]
    rw [eq]
    exact row _ _ _ hk

private def InRound (m q : ℕ) (i : Round B w) (x : Version) :=
  let a := (offset m i).1
  a ≤ x.1 ∧ x.1 < a+5*m ∧
    if x.1 < a+m ∨ a+4*m ≤ x.1 then x.2 = i.2.val
    else i.2.val*q ≤ x.2 ∧ x.2 < (i.2.val+1)*q

variable {i j : Round B w} {x y : Version}

private theorem src_in (i : Round B w) (t : Fin m) :
    InRound m q i (startAt (offset m i) t) := by
  simp only [InRound,startAt,offset]
  split <;> simp <;> omega

private theorem save_in (i : Round B w) (t : Fin m) : InRound m q i (save i t) := by
  simp only [InRound,save]
  rw [ite_eq_left (Or.inr (Nat.le_add_right _ _))]
  exact ⟨by omega,by omega,True.intro⟩

private theorem dst_in (hq : q ≤ m) (i : Round B w) (p : Fin m × Fin q) :
    InRound m q i (point (offset m i) p) := by
  simp only [InRound,point,offset,Nat.add_mul,Nat.one_mul]
  split <;> omega

private theorem sig_in (i : Round B w) (p : Fin m × Fin q) :
    InRound m q i (bell (offset m i) p) := by
  simp only [InRound,bell,offset,Nat.add_mul,Nat.one_mul]
  split <;> omega

private theorem block_eq (hi : InRound m q i x) (hj : InRound m q j y) (hk : x.1 = y.1) :
    i.1 = j.1 := by
  have h {i j : Round B w} {x y} (hi : InRound m q i x) (hj : InRound m q j y)
      (hk : x.1 = y.1) : ¬ i.1.val < j.1.val := by
    intro he
    have ht := Nat.mul_le_mul_right (5*m) (show i.1.val+1 ≤ j.1.val from he)
    rw [Nat.add_mul,Nat.one_mul] at ht
    have hi' := hi.2.1
    have hj' := hj.1
    simp only [offset] at hi' hj'
    omega
  exact Fin.ext (Nat.le_antisymm (Nat.le_of_not_gt (h hj hi hk.symm))
    (Nat.le_of_not_gt (h hi hj hk)))

private theorem unique (hi : InRound m q i x) (hj : InRound m q j x) : i = j := by
  have h := block_eq hi hj rfl
  refine Prod.ext h (Fin.ext ?_)
  have ha := hi.2.2
  have hb := hj.2.2
  simp only [offset,h] at ha hb
  split at ha <;> simp_all only [ite_true,ite_false]
  rcases lt_trichotomy i.2.val j.2.val with he | he | he
  · have := Nat.mul_le_mul_right q (show i.2.val+1 ≤ j.2.val from he)
    omega
  · exact he
  · have := Nat.mul_le_mul_right q (show j.2.val+1 ≤ i.2.val from he)
    omega

private structure Stored (F : Tables B w m q) (is : List (Round B w)) (g : Graph) : Prop where
  good : Good 2 (rounds F is) g
  bounded : ∀ x ∈ g.vers, ∃ i ∈ is, InRound m q i x
  own : ∀ (i : Round B w) (p : Fin m × Fin q) y, y ∈ g.vers →
    y.1 = (bell (offset m i) p).1 → Has g p.1.val y y.1
  src : ∀ i ∈ is, ∀ t : Fin m, startAt (offset m i) t ∈ g.vers
  row : ∀ i ∈ is, ∀ t : Fin m, save i t ∈ g.vers ∧ ∀ j : Fin m, ∀ a : Fin q,
    Hits g.le (g.past (save i t)) (startAt (offset m i) j) (some (point (offset m i) (j,a)).1)
      ↔ a.val < (F i (j,t)).val

private theorem advance {F : Tables B w m q} {is : List (Round B w)} (h : Stored F is g)
    (hq : q ≤ m) (hi : i ∉ is) : ∃ b, Stored F (is ++ [i]) b := by
  let r := offset m i
  have absent {x} (hx : InRound m q i x) : x ∉ g.vers := by
    intro he
    obtain ⟨j,hj,hj'⟩ := h.bounded _ he
    exact hi (unique hx hj' ▸ hj)
  have hr : Ready g r m q :=
    ⟨fun t => absent (src_in i t),fun p => absent (dst_in hq i p),
      fun p => absent (sig_in i p),h.own i⟩
  obtain ⟨p,hp,kp,vp,op,rp⟩ := period_spec h.good hr (F i)
  have fresh (t : Fin m) : save i t ∉ p.vers := by
    rw [vp,or_iff_right (absent (save_in i t))]
    rintro (⟨j,he⟩ | ⟨a,he | he⟩) <;>
      simp only [r,save,startAt,point,bell,Prod.mk.injEq] at he <;> omega
  obtain ⟨b,hb,kb,vb,_,rb⟩ := saved hp ((offset m i).1+4*m) (save i)
    (fun _ _ he => Fin.ext (Nat.add_left_cancel (Prod.mk.inj he).1))
    (fun _ => Nat.le_add_right _ _) fresh (List.finRange m) (List.nodup_finRange m)
  have keep := kp.trans kb
  refine ⟨b,?_,?_,?_,?_,?_⟩
  · simpa [rounds,runRound] using hb
  · intro y hy
    rw [vb,vp] at hy
    rcases hy with (hy | ⟨t,rfl⟩ | ⟨a,rfl | rfl⟩) | ⟨t,_,rfl⟩
    · obtain ⟨j,hj,hj'⟩ := h.bounded _ hy
      exact ⟨j,List.mem_append_left _ hj,hj'⟩
    · exact ⟨i,by simp,src_in i t⟩
    · exact ⟨i,by simp,dst_in hq i a⟩
    · exact ⟨i,by simp,sig_in i a⟩
    · exact ⟨i,by simp,save_in i t⟩
  · intro j a y hy he
    rw [vb,vp] at hy
    have same {x} (hx : InRound m q i x) (e : x.1 = (bell (offset m j) a).1) :
        (offset m i).1 = (offset m j).1 := by
      simp only [offset,block_eq hx (sig_in j a) e]
    rcases hy with (hy | ⟨t,rfl⟩ | ⟨u,rfl | rfl⟩) | ⟨t,_,rfl⟩
    · exact keep.sess _ _ _ (h.own j a _ hy he)
    · have := same (src_in i t) he
      simp only [r,startAt,bell] at he; omega
    · have := same (dst_in hq i u) he
      simp only [r,point,bell] at he; omega
    · have := same (sig_in i u) he
      simp only [r,bell] at he
      rw [show a.1.val = u.1.val by omega]
      exact kb.sess _ _ _ (op u)
    · have := same (save_in i t) he
      simp only [save,bell] at he; omega
  · intro j hj t
    rcases List.mem_append.mp hj with hj | hj
    · exact keep.sub (h.src j hj t)
    obtain rfl := List.mem_singleton.mp hj
    exact kb.sub ((vp _).mpr (.inr (.inl ⟨t,rfl⟩)))
  · intro j hj t
    rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨ht,he⟩ := h.row j hj t
      exact ⟨keep.sub ht,fun u a => (keep.past _ ht _ _).trans (he u a)⟩
    obtain rfl := List.mem_singleton.mp hj
    obtain ⟨ht,he⟩ := rb t (by simp)
    exact ⟨ht,fun u a => (he _ _ (by simp only [point]; omega)).trans (rp u a t)⟩

private theorem stored (F : Tables B w m q) (hq : q ≤ m)
    (is : List (Round B w)) (hn : is.Nodup) : ∃ g, Stored F is g := by
  induction is using List.reverseRecOn with
  | nil =>
    refine ⟨Graph.empty,⟨⟨Admissible.writerFirst_nil,fresh_nil _⟩,rfl⟩,?_,?_,?_,?_⟩ <;>
      simp [Graph.empty]
  | append_singleton is i ih =>
    obtain ⟨g,hg⟩ := ih (List.nodup_append'.mp hn).1
    exact advance hg hq (List.nodup_cons.mp (List.nodup_append_comm.mp hn)).1

/-- Run all `B*w` periods with writers below `m` and the next `m` readers. -/
def history (F : Tables B w m q) := rounds F (Subsets.items B w)

/-- For `q ≤ m`, the run with `m` writers and `m` readers succeeds at depth two.
Each source and saved row stays among the last `w` versions of its key.
Each saved row has the marks for exactly the selected prefixes of its round. -/
theorem record_rounds (F : Tables B w m q) (hq : q ≤ m) :
    ∃ g, Good 2 (history F) g ∧ ∀ i : Round B w,
      (∀ t : Fin m, i.2.val ∈ (versions (history F) (startAt (offset m i) t).1).take w) ∧
      ∀ t : Fin m, i.2.val ∈ (versions (history F) (save i t).1).take w ∧
        ∀ j : Fin m, ∀ a : Fin q,
          Hits g.le (g.past (save i t)) (startAt (offset m i) j)
            (some (point (offset m i) (j,a)).1) ↔ a.val < (F i (j,t)).val := by
  obtain ⟨g,h⟩ := stored F hq (Subsets.items B w) (List.nodup_dedup _)
  refine ⟨g,h.good,fun i => ?_⟩
  have fresh {k : ℕ} (hi : InRound m q i (k,i.2.val)) (hv : (k,i.2.val) ∈ g.vers)
      (hk : k < (offset m i).1+m ∨ (offset m i).1+4*m ≤ k) :
      i.2.val ∈ (versions (history F) k).take w := by
    have hm : ∀ v, v ∈ versions (history F) k ↔ (k,v) ∈ g.vers := by
      intro v
      rw [vers_run h.good.run,mem_versions]
      rfl
    apply Tags.source_fresh h.good.adm.1.1 ((⟨k,Nat.lt_succ_self _⟩ : Fin (k+1)),i.2)
    · intro v he
      obtain ⟨j,_,hj⟩ := h.bounded _ ((hm v).mp he)
      have ha := hj.2.2
      simp only [offset,← block_eq hi hj rfl] at ha hk
      rw [ite_eq_left hk] at ha
      exact ha.symm ▸ j.2.isLt
    · exact (hm _).mpr hv
  constructor
  · intro t
    exact fresh (src_in i t) (h.src i (Subsets.mem_items i) t) (by simp [startAt])
  intro t
  obtain ⟨hv,he⟩ := h.row i (Subsets.mem_items i) t
  exact ⟨fresh (save_in i t) hv (by simp [save]),he⟩

/-- For `1 ≤ q ≤ m`, all periods use sessions below `2*m`, keys below `B*(5*m)`
and values below `w*q`. -/
theorem names_rounds (F : Tables B w m q) (hp : 1 ≤ q) (hq : q ≤ m) :
    NamesBelow (2*m) (B*(5*m)) (w*q) (history F) := by
  intro a ha
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
  have hk := Nat.mul_le_mul_right (5*m) i.1.isLt
  rw [Nat.succ_mul] at hk
  rcases List.mem_append.mp hi with hi | hi
  · exact (names (offset m i) (F i) hp).mono (by omega) (by simp only [offset]; omega)
      (Nat.mul_le_mul_right q i.2.isLt) a hi
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hi
  have hw : w ≤ w*q := by simpa using Nat.mul_le_mul_left w hp
  simp [writeAt,save,offset,Op.key,Op.val]
  omega

end IsolationMonitoring.Optimal.CC.Window.Cuts
