module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowTags

/-!
# A write followed by reads of its value

`send` writes one version and supplies it to a list of sessions.
When the writer has all previous versions of that key in its frontier,
the reads need no new order edges. `send_marks` gives the session marks
after this list and also covers a write without readers. The version rows
of earlier writes keep all their key marks.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Cuts

open History Staleness ManyKeys Tags OnlineChecker
open Txn (writes mem_writes)

variable {l : List (Arrival ℕ ℕ)} {d s : ℕ} {g : Graph} {z : Version}

/-- Session `s` writes `z`. Each session in `rs` reads `z` in list order. -/
def send (s : ℕ) (z : Version) (rs : List ℕ) :=
  writeAt s z :: rs.map fun u => Probes.read u z

/-- In the full graph, the source reaches some version of the session frontier. -/
def Reaches (g : Graph) (u : ℕ) (x : Version) := ∃ k, Has g u x k

/-- The second graph keeps the versions, the key marks on their rows and
all positive session marks of the first graph. -/
structure Keeps (g p : Graph) : Prop where
  /-- Every old version remains present. -/
  sub : g.vers ⊆ p.vers
  /-- Each old version row keeps all its positive and negative key tests. -/
  past : ∀ y ∈ g.vers, ∀ x k,
    Hits p.le (p.past y) x (some k) ↔ Hits g.le (g.past y) x (some k)
  /-- All session marks persist. -/
  sess : ∀ s x k, Has g s x k → Has p s x k

/-- Every graph keeps its own versions and marks. -/
theorem Keeps.refl (g : Graph) : Keeps g g := ⟨fun _ h => h,by simp,fun _ _ _ h => h⟩

/-- Two successive graph extensions that keep the old rows also keep
the rows of the first graph through both extensions. -/
theorem Keeps.trans {p q : Graph} (h : Keeps g p) (e : Keeps p q) : Keeps g q :=
  ⟨fun _ hy => e.sub (h.sub hy),fun y hy x k => (e.past y (h.sub hy) x k).trans
    (h.past y hy x k),fun s x k hm => e.sess _ _ _ (h.sess s x k hm)⟩

private def Latest (g : Graph) (z : Version) :=
  ∀ y ∈ g.vers, y.1 = z.1 → g.le y z = true

private theorem hear (hg : Good d l g) (hl : Latest g z)
    (hz : z.2 ∈ (versions l z.1).take d) (rs : List ℕ) :
    ∃ q, Good d (l ++ rs.map (fun u => Probes.read u z)) q ∧ q.vers = g.vers ∧
      q.le = g.le ∧ q.past = g.past ∧
      ∀ u x k, Has q u x k ↔ Has g u x k ∨ u ∈ rs ∧ Hits g.le (g.past z) x (some k) := by
  induction rs generalizing l g with
  | nil => exact ⟨g,by simpa using hg,rfl,rfl,rfl,by simp⟩
  | cons a rs ih =>
    have hv := (vers_run hg.run z).mpr (mem_versions.mp (List.mem_of_mem_take hz))
    let P := g.sess a ∪ g.past z
    have sub {y} (hy : y ∈ P) : y ∈ g.vers :=
      (Finset.mem_union.mp hy).elim hg.live.inv.sess_mem (fun e => (hg.live.inv.past_mem e).2)
    have hn : conflict g.le P z = false := by
      rw [Bool.eq_false_iff,ne_eq,conflict,decide_eq_true_eq]
      rintro ⟨y,hy,he,hne,hr⟩
      exact hne (hg.live.inv.rep.antisymm hg.live.acyclic he (hl y (sub hy) he) hr)
    have he : extend g.le P z = g.le := by
      apply Order.ext
      intro x y
      rw [Bool.eq_iff_iff,extend_apply,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨?_,Or.inl⟩
      rintro (h | ⟨⟨w,hw,hk,ht⟩,hy⟩)
      · exact h
      · exact hg.live.inv.rep.trans (hg.live.inv.rep.trans ht (hl w (sub hw) hk)) hy
    let p := g.push a P ∅ g.le
    have hp : Good d (l ++ [Probes.read a z]) p := by
      refine ⟨stale_append_read_iff.mpr ⟨hg.adm,hz⟩,?_⟩
      rw [run_concat_of_some hg.run]
      unfold P at hn he
      simp [Graph.step,Graph.parents,infer,hv,hn,he,p,P]
      rfl
    have ep : p.le = g.le := addWriter_empty _ _
    have ev : p.vers = g.vers := by simp [p,Graph.push]
    have past : p.past = g.past := by
      funext x
      simpa [p,Graph.past_push,addWriter_empty] using (hg.live.inv.past x).closed hg.live.inv
    have hread (u x k) : Has p u x k ↔ Has g u x k ∨ u = a ∧
        Hits g.le (g.past z) x (some k) := by
      unfold Has
      rw [show p.sess u = _ from Graph.sess_push _ _ _ _ _ _]
      erw [hits_close hp.live.inv hp.live.acyclic]
      rw [ep]
      by_cases hu : u = a
      · subst u
        simp [P,Hits,Finset.mem_union,or_and_right,exists_or]
      · simp [hu]
    obtain ⟨q,hq,eq,el,ep',hr⟩ := ih hp (by unfold Latest; rw [ev,ep]; exact hl)
      (by rw [versions_concat]; exact hz)
    rw [List.map_cons,List.append_cons]
    refine ⟨q,hq,eq.trans ev,el.trans ep,ep'.trans past,fun u x k => ?_⟩
    rw [hr,hread,ep,past,List.mem_cons,or_and_right,or_assoc]

/-- On a successful full run at depth `d+1`, let `z` be absent. If `rs` is
nonempty, assume that session `s` has all previous versions of that key.
After `send s z rs`, the run is still successful at this depth. Its versions
include just one new pair. Old version rows keep all key marks.
The writer and the readers gain the writer's marks
and a mark for the new key from each source that reaches the writer or equals `z`. -/
theorem send_marks (hg : Good (d+1) l g) (hz : z ∉ g.vers) (s : ℕ) (rs : List ℕ)
    (ho : rs ≠ [] → ∀ y ∈ g.vers, y.1 = z.1 → y ∈ g.sess s) :
    ∃ q, Good (d+1) (l ++ send s z rs) q ∧ q.vers = g.vers ∪ {z} ∧ Keeps g q ∧
      ∀ u x k, Has q u x k ↔ Has g u x k ∨ (u = s ∨ u ∈ rs) ∧
        (Has g s x k ∨ (x = z ∨ Reaches g s x) ∧ z.1 = k) := by
  let p := g.push s (g.sess s) {z} g.le
  have hp := hg.write s hz
  have fresh : ∀ y ∈ g.vers, y ∉ ({z} : Finset Version) :=
    fun _ hy e => hz (Finset.mem_singleton.mp e ▸ hy)
  have reach (x) : (∃ y ∈ g.sess s, g.le x y = true) ↔ Reaches g s x := by
    constructor
    · rintro ⟨y,hy,he⟩
      exact ⟨y.1,hits_key.mpr ⟨y,hy,rfl,he⟩⟩
    · rintro ⟨k,hk⟩
      obtain ⟨y,hy,_,he⟩ := hits_key.mp hk
      exact ⟨y,hy,he⟩
  have update (x k) : Hits p.le (g.sess s ∪ {z}) x (some k) ↔
      Has g s x k ∨ (x = z ∨ Reaches g s x) ∧ z.1 = k := by
    erw [hits_new (extends_old hg.live.inv) fresh,reach]
    simp [Has,Tag,@eq_comm ℕ k]
  have row (u x k) : Has p u x k ↔ Has g u x k ∨ u = s ∧
      (Has g s x k ∨ (x = z ∨ Reaches g s x) ∧ z.1 = k) := by
    unfold Has
    rw [show p.sess u = _ from Graph.sess_push _ _ _ _ _ _]
    erw [hits_close hp.live.inv hp.live.acyclic]
    by_cases hu : u = s
    · subst u
      rw [ite_eq_left rfl,update]
      simp [Has]
    · erw [ite_eq_right hu,hits_old (W := {z}) (fun y hy => fresh y (hg.live.inv.sess_mem hy))]
      simp [hu]
  have kept : Keeps g p := by
    refine ⟨fun _ hy => Finset.mem_union_left _ hy,?_,fun u x k h => (row u x k).mpr (.inl h)⟩
    intro y hy x k
    rw [show p.past y = _ from Graph.past_push _ _ _ _ _ _,ite_eq_right (fresh y hy)]
    erw [hits_close hp.live.inv hp.live.acyclic]
    exact hits_old (W := {z}) fun _ hm => fresh _ (hg.live.inv.past_mem hm).2
  rw [send,List.append_cons]
  by_cases h : rs = []
  · subst rs
    exact ⟨p,by simpa using hp,rfl,kept,by simpa using row⟩
  have hl : Latest p z := by
    intro y hy he
    apply addWriter_iff.mpr
    refine .inr ⟨Finset.mem_singleton_self _,?_⟩
    rcases Finset.mem_union.mp hy with hy | hy
    · exact .inr ⟨y,ho h y hy he,hg.live.inv.refl hy⟩
    · exact .inl hy
  have hv : z.2 ∈ (versions (l ++ [writeAt s z]) z.1).take (d+1) := by
    rw [versions_concat,mem_writes.mp (show z ∈ writes (writeAt s z).txn by simp)]
    simp
  obtain ⟨q,hq,eq,el,ep,hr⟩ := hear hp hl hv rs
  have keep : Keeps p q :=
    ⟨fun _ hy => eq.symm ▸ hy,by rw [el,ep]; intros; rfl,
      fun u x k h => (hr u x k).mpr (.inl h)⟩
  refine ⟨q,hq,eq,kept.trans keep,fun u x k => ?_⟩
  rw [hr,row,show p.past z = _ from Graph.past_push _ _ _ _ _ _,
    ite_eq_left (Finset.mem_singleton_self _)]
  erw [hits_close hp.live.inv hp.live.acyclic,update]
  rw [or_and_right (a := u = s) (b := u ∈ rs),or_assoc]

end IsolationMonitoring.Optimal.CC.Window.Cuts
