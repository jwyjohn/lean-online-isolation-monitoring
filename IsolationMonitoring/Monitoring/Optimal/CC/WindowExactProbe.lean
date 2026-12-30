module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactFutures
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowExactWrite
import all IsolationMonitoring.Monitoring.Optimal.CC.WindowObserve

/-!
# Common probes for requests on CC windows

Two successful prefixes can use the same fresh names for a request.
The probe uses two reads for a version row. For a session row, it first
writes on an unselected key.
`agree_of_window` proves that on prefixes with equal windows and no separation, every
list of selected requests gives the same success bit and, on success, the
same selected marks of sources with room.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window.Query

open ManyKeys OnlineChecker

variable {F : Scope} {d : ℕ} {l r : List (Arrival ℕ ℕ)} {i : Index}
  {B D : Table} {σ τ : State} {x y : Version} {es : List Request}

private theorem from_version (p : Reach F d l B σ) (q : Reach F d r D τ)
    (hy : y ∈ live σ.cells) (hy' : y ∈ live τ.cells)
    (hp : F.Same B i σ.paths (.inr y)) (hq : F.Same D i τ.paths (.inr y))
    (hx : x ∈ live F.cells) :
    ∃ w : List (Arrival ℕ ℕ), w.length = 2 ∧
      Result F d (l ++ w) (link (live F.cells) B (lookup B i) x) ∧
      Result F d (r ++ w) (link (live F.cells) D (lookup D i) x) := by
  let top := (l ++ r).toFinset.sup Arrival.sid
  let s := top + F.sessions.sup id + 1
  have hs : s ∉ F.sessions := by
    intro m
    have h : s ≤ F.sessions.sup id := Finset.le_sup (f := id) m
    unfold s at h
    omega
  have hu : ∀ a ∈ l ++ r, a.sid ≠ s := by
    intro a ha
    have h : a.sid ≤ top := Finset.le_sup (List.mem_toFinset.mpr ha)
    unfold s
    omega
  obtain ⟨_,p',h₁⟩ := p.copy hs (fun a ha => hu a (List.mem_append_left _ ha)) hy hp
  obtain ⟨_,q',h₂⟩ := q.copy hs (fun a ha => hu a (List.mem_append_right _ ha)) hy' hq
  refine ⟨[Probes.read s y, Probes.read s x],rfl,?_⟩
  simpa only [List.append_assoc,List.singleton_append] using
    And.intro (p'.test hs h₁ hx) (q'.test hs h₂ hx)

/-- One request on a selected row and live target has a common implementation
with at most three admissible arrivals on the two successful prefixes. -/
theorem probe (p : Reach F d l B σ) (q : Reach F d r D τ)
    (hi : F.row i) (hx : x ∈ live F.cells) :
    ∃ w : List (Arrival ℕ ℕ), w.length ≤ 3 ∧
      Result F d (l ++ w) (link (live F.cells) B (lookup B i) x) ∧
      Result F d (r ++ w) (link (live F.cells) D (lookup D i) x) := by
  cases i with
  | inr y =>
    obtain ⟨w,hw,h⟩ := from_version p q (p.live_sub hi) (q.live_sub hi)
      (p.rows _ hi) (q.rows _ hi) hx
    exact ⟨w,by omega,h⟩
  | inl s =>
    let k := F.keys.sup id + 1
    have hk : k ∉ F.keys := by
      intro m
      have h : k ≤ F.keys.sup id := Finset.le_sup (f := id) m
      exact Nat.not_succ_le_self _ h
    obtain ⟨z,hz,_,_,hu,hv⟩ := common_version l r (k,0) (k,0)
    have h : z.1 ∉ F.keys := by rw [hz]; exact hk
    obtain ⟨_,p',hy,hp⟩ := p.write hi h hu
    obtain ⟨_,q',hy',hq⟩ := q.write hi h hv
    obtain ⟨w,hw,ha,hb⟩ := from_version p' q' hy hy' hp hq hx
    refine ⟨writeAt s z :: w,by simp [hw],?_⟩
    simpa only [List.append_assoc,List.singleton_append] using And.intro ha hb

/-- Agreement on the verdict for indistinguishable admissible inputs. -/
theorem success_iff (hl : Admissible.stale d l) (hr : Admissible.stale d r)
    (hn : ¬ Distinguishable .cc (Admissible.stale d) l r) :
    ((windowChecker d).run l : Option State).isSome = true ↔
    ((windowChecker d).run r : Option State).isSome = true := by
  change (windowChecker d).verdictAfter l = true ↔ (windowChecker d).verdictAfter r = true
  rw [monitors _ _ hl,monitors _ _ hr]
  exact not_not.mp fun h => hn ⟨[],by simpa using hl,by simpa using hr,by simpa using h⟩

/-- Both lists of requests fail, or both succeed with equal selected marks
of sources with room. -/
def Agree (F : Scope) (d : ℕ) : Option Table → Option Table → Prop
  | none, none => True
  | some B, some D => ∀ i, F.row i → ∀ a ∈ free d F.cells, ∀ t, F.tag t →
      ((i,a,t) ∈ B ↔ (i,a,t) ∈ D)
  | _, _ => False

private theorem agree_nil (p : Reach F d l B σ) (q : Reach F d r D τ)
    (hw : SameWindow d l r)
    (hn : ¬ Distinguishable .cc (Admissible.stale d) l r) :
    Agree F d (some B) (some D) := by
  obtain ⟨_, hg, hc, hp⟩ := Observe.graph p.depth p.adm p.run
  obtain ⟨_, hh, he, hq⟩ := Observe.graph q.depth q.adm q.run
  have eq := (sameWindow_iff_cells hc he).mp hw
  rw [← eq] at he hq
  intro i hi a ha t ht
  obtain ⟨ha,c,hm,e,h⟩ := Finset.mem_filter.mp ha
  rw [p.rows i hi a ha t ht, q.rows i hi a ha t ht, hp, hq]
  refine and_congr_right fun hrow => and_congr_right fun hsrc => ?_
  cases d with
  | zero => exact False.elim (Nat.not_succ_le_zero _ p.depth)
  | succ d => exact Observe.row hg hh hn hc he hrow hsrc (.inr ⟨c,p.cells hm,e,h⟩)

/-- Let two successful prefixes match their tables on the same scope at depth at least
two. Assume equal ordered windows and no distinguishing continuation. Requests on selected
rows and live targets give equal success bits and, on success, equal selected marks
of sources with room. -/
theorem agree_of_window (p : Reach F d l B σ) (q : Reach F d r D τ)
    (hw : SameWindow d l r)
    (hn : ¬ Distinguishable .cc (Admissible.stale d) l r)
    (he : ∀ e ∈ es, F.row e.1 ∧ e.2 ∈ live F.cells) :
    Agree F d (applyRows (live F.cells) B es) (applyRows (live F.cells) D es) := by
  induction es generalizing B D l r σ τ with
  | nil => exact agree_nil p q hw hn
  | cons e es ih =>
    obtain ⟨hi,hx⟩ := he e List.mem_cons_self
    obtain ⟨w,_,ha,hb⟩ := probe p q hi hx
    have hm : ¬ Distinguishable .cc (Admissible.stale d) (l ++ w) (r ++ w) :=
      fun h => hn (distinguishable_of_append h)
    have hv := success_iff ha.1 hb.1 hm
    rw [applyRows,applyRows]
    cases hu : link (live F.cells) B (lookup B e.1) e.2 <;>
      cases ht : link (live F.cells) D (lookup D e.1) e.2 <;>
        rw [hu] at ha <;> rw [ht] at hb
    · exact True.intro
    · obtain ⟨_,q'⟩ := hb.2
      have h : (windowChecker d).run (l ++ w) = none := ha.2
      rw [h,q'.run] at hv
      simp at hv
    · obtain ⟨_,p'⟩ := ha.2
      have h : (windowChecker d).run (r ++ w) = none := hb.2
      rw [h,p'.run] at hv
      simp at hv
    obtain ⟨_,p'⟩ := ha.2
    obtain ⟨_,q'⟩ := hb.2
    exact ih p' q' (hw.append w) hm (fun e m => he e (List.mem_cons_of_mem _ m))

/-- If the two prefixes have the same admissible futures and no separation,
each list of requests on selected rows and live targets gives equal success
bits and equal selected marks of sources with room on success. -/
theorem agree (p : Reach F d l B σ) (q : Reach F d r D τ)
    (hf : SameFutures (Admissible.stale d) l r)
    (hn : ¬ Distinguishable .cc (Admissible.stale d) l r)
    (he : ∀ e ∈ es, F.row e.1 ∧ e.2 ∈ live F.cells) :
    Agree F d (applyRows (live F.cells) B es) (applyRows (live F.cells) D es) :=
  agree_of_window p q ((sameFutures_stale_iff p.adm q.adm).mp hf).1 hn he

end IsolationMonitoring.Optimal.CC.Window.Query
