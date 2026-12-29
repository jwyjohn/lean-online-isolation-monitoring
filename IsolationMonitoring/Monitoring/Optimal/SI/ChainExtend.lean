module

public import IsolationMonitoring.Monitoring.Optimal.SI.ChainStep

/-!
# Extension of the labels of the one-key checker

`Change` describes the effect of an arrival on the state and gives a label for it.
`Inv.extend` shows that the new state and the labels describe the longer history.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.SI.OneKey

open History

variable {ν : Type} [DecidableEq ν] {l : List (Arrival Unit ν)} {a : Arrival Unit ν}
  {σ τ : Core ν} {lab : TxnId → Option (ν × ℕ)} {z : Option (ν × ℕ)}

/-- The changes to the state and the label `z` for the new transaction. -/
structure Change (σ : Core ν) (a : Arrival Unit ν) (τ : Core ν) (z : Option (ν × ℕ)) : Prop where
  /-- The new state is well-formed. -/
  wf : τ.WF
  /-- Only the last write can change a version entry. -/
  keep : ∀ c, a.txn.lastWrite () ≠ some c → τ.ver c = σ.ver c
  /-- A writer gets an even position. Each version after the first has a parent. -/
  write : ∀ c, a.txn.lastWrite () = some c →
    ∃ r d, τ.ver c = some (r, d) ∧ z = some (r, 2 * d) ∧
      ∀ i, d = i + 1 → (r, i) ∈ σ.readEntries a
  /-- Each resolved read gives the same label. -/
  read : ∀ r d, (r, d) ∈ σ.readEntries a →
    z = some (r, 2 * d + if (a.txn.lastWrite ()).isSome then 2 else 1)
  /-- The new order keeps the old constraints and can add one constraint. -/
  order : τ.before = σ.before ∨
    ∃ c, τ.before = σ.join a.sid c ∧
      (a.txn.lastWrite () = some c ∨ ∃ i, (c, i) ∈ σ.readEntries a)
  /-- The new label is at or after the old bound. -/
  lower : LabLe τ.before (σ.bound a.sid) z
  /-- The new bound includes the label. -/
  upper : LabLe τ.before z (τ.bound a.sid)
  /-- The other sessions keep their current version. -/
  other : ∀ s, s ≠ a.sid → τ.cur s = σ.cur s
  /-- The new current version comes from the old state, a read or a write. -/
  current : ∀ x, τ.cur a.sid = some x → σ.cur a.sid = some x ∨ x ∈ σ.readEntries a ∨
    ∃ c, a.txn.lastWrite () = some c ∧ τ.ver c = some x

theorem Change.mono (m : Change σ a τ z) (p q : ν) (hb : σ.before p q = true) :
    τ.before p q = true := by
  rcases m.order with e | ⟨c, e, _⟩
  · rw [e]
    exact hb
  · rw [e]
    exact Core.before_le_join hb

namespace Inv

variable (h : Inv (ofTrace l) σ lab) (ha : Admissible.noLateWriter (l ++ [a]))
  (m : Change σ a τ z)

include h ha m

theorem keep_ver {c : ν} {x : ν × ℕ} (hv : σ.ver c = some x) : τ.ver c = some x := by
  have hn : a.txn.lastWrite () ≠ some c := fun hw => by
    rw [h.fresh ha hw] at hv
    cases hv
  rw [m.keep _ hn, hv]

theorem keep_slot {x : ν × ℕ} {w : TxnId} (hw : Slot (ofTrace l) σ x w) :
    Slot (ofTrace (l ++ [a])) τ x w := by
  obtain ⟨c, hv, hw⟩ := hw
  exact ⟨c, h.keep_ver ha m hv,
    writer?_of_le (ofTrace_le_of_prefix (List.prefix_append _ _)) ha.1 hw⟩

omit h in
theorem slot_cases {x : ν × ℕ} {w : TxnId} (hw : Slot (ofTrace (l ++ [a])) τ x w) :
    Slot (ofTrace l) σ x w ∨
      w = (ofTrace l).nextId a.sid ∧ z = some (x.1, 2 * x.2) ∧
        ∀ i, x.2 = i + 1 → (x.1, i) ∈ σ.readEntries a := by
  obtain ⟨c, hv, hw⟩ := hw
  rw [writer?_ofTrace_concat ha.1] at hw
  split at hw
  · rename_i hc
    obtain ⟨r, d, he, hz, hp⟩ := m.write c hc
    obtain rfl := Option.some.inj (hv.symm.trans he)
    exact Or.inr ⟨(Option.some.inj hw).symm, hz, hp⟩
  · rename_i hn
    rw [m.keep c hn] at hv
    exact Or.inl ⟨c, hv, hw⟩

theorem extend_current {s : ℕ} {x : ν × ℕ} (hx : τ.cur s = some x) :
    ∃ w t, Slot (ofTrace (l ++ [a])) τ x w ∧ t ∈ ofTrace (l ++ [a]) ∧ t.sid = s ∧
      (w = t ∨ (ofTrace (l ++ [a])).toAbs.wrK () w t) := by
  have le := ofTrace_le_of_prefix (List.prefix_append l [a])
  have old : σ.cur s = some x →
      ∃ w t, Slot (ofTrace (l ++ [a])) τ x w ∧ t ∈ ofTrace (l ++ [a]) ∧ t.sid = s ∧
        (w = t ∨ (ofTrace (l ++ [a])).toAbs.wrK () w t) := by
    intro hc
    obtain ⟨w, t, hw, ht, hs, hr⟩ := h.current hc
    exact ⟨w, t, h.keep_slot ha m hw, mem_of_le le ht, hs,
      hr.imp_right fun h => (wrK_concat ha).mpr (Or.inl h)⟩
  by_cases e : s = a.sid
  · subst s
    have hn := nextId_mem_ofTrace_split l [] a
    rcases m.current x hx with hc | hr | ⟨c, hw, hv⟩
    · exact old hc
    · obtain ⟨w, hw, hr'⟩ := h.read_slot ha hr
      exact ⟨w, _, h.keep_slot ha m hw, hn, rfl, Or.inr hr'⟩
    · exact ⟨_, _, ⟨c, hv, writer?_ofTrace_split ha.1 hw⟩, hn, rfl, Or.inl rfl⟩
  · rw [m.other s e] at hx
    exact old hx

/-- The new transaction gets the label `z`. Each old transaction keeps its label.
The resulting labels and state describe the extended history. -/
theorem extend : Inv (ofTrace (l ++ [a])) τ
    (Function.update lab ((ofTrace l).nextId a.sid) z) := by
  have le := ofTrace_le_of_prefix (List.prefix_append l [a])
  have old : ∀ {t}, t ∈ ofTrace l →
      Function.update lab ((ofTrace l).nextId a.sid) z t = lab t :=
    fun ht => Function.update_of_ne (ne_nextId_of_mem ht) _ _
  have lower : ∀ {t : TxnId}, t ∈ ofTrace l → t.sid = a.sid → LabLe τ.before (lab t) z := by
    intro t ht hs
    have he := h.bound ht
    rw [hs] at he
    exact LabLe.trans (b := τ.before) m.wf.before_trans (he.mono m.mono) m.lower
  refine ⟨m.wf, ?_, ?_, ?_, ?_, ?_, ?_, fun hx => h.extend_current ha m hx, ?_⟩
  · intro c
    rw [writer?_ofTrace_concat_isSome_iff]
    by_cases hw : a.txn.lastWrite () = some c
    · obtain ⟨r, d, hv, _⟩ := m.write c hw
      simp [hv, hw]
    · rw [m.keep c hw, h.ver, or_iff_left hw]
  · intro r d w hw
    rcases slot_cases ha m hw with hs | ⟨rfl, hz, _⟩
    · rw [old hs.mem, h.writer hs]
    · rw [Function.update_self]
      exact hz
  · intro r d w t hw hr
    rcases (wrK_concat ha).mp hr with hold | ⟨rfl, c, he, hc⟩
    · have ht := mem_of_mem_reads hold
      rw [old ht, txn_of_le le ht]
      have hs := (slot_cases ha m hw).resolve_right fun hn =>
        ne_nextId_of_mem (writer_mem_of_mem_reads hold) hn.1
      exact h.reader hs hold
    · rw [Function.update_self, txn_ofTrace_split]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((h.ver c).mpr (by simp [hc]))
      have hs : Slot (ofTrace l) σ x w := ⟨c, hx, hc⟩
      have e := (h.keep_slot ha m hs).eq_entry hw
      exact m.read r d (Core.mem_readEntries.mpr ⟨c, he, e ▸ hx⟩)
  · intro r d w hw
    rcases slot_cases ha m hw with hs | ⟨rfl, _, hp⟩
    · obtain ⟨p, he, hr⟩ := h.parent hs
      exact ⟨p, h.keep_slot ha m he, (wrK_concat ha).mpr (Or.inl hr)⟩
    · obtain ⟨p, he, hr⟩ := h.read_slot ha (hp d rfl)
      exact ⟨p, h.keep_slot ha m he, hr⟩
  · intro u v hs
    rw [ofTrace_concat] at hs
    rcases so_push.mp hs with he | ⟨⟨hu, hsid⟩, rfl⟩
    · rw [old he.mem_left, old he.mem_right]
      exact (h.session he).mono m.mono
    · rw [old hu, Function.update_self]
      exact lower hu hsid
  · intro t ht
    rw [ofTrace_concat] at ht
    rcases mem_push.mp ht with ht | rfl
    · rw [old ht]
      by_cases e : t.sid = a.sid
      · rw [e]
        exact LabLe.trans (b := τ.before) m.wf.before_trans (lower ht e) m.upper
      · rw [Core.bound, m.other _ e]
        exact (h.bound ht).mono m.mono
    · rw [Function.update_self]
      exact m.upper
  · intro co hc r q hb
    rcases m.order with e | ⟨c, e, hc'⟩
    · rw [e] at hb
      exact h.old_before ha hc hb
    · rw [e] at hb
      exact h.join_before ha hc hc' hb

end Inv

end IsolationMonitoring.Optimal.SI.OneKey
