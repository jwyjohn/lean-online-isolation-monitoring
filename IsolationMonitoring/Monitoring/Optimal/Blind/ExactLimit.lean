module

public import IsolationMonitoring.Monitoring.Optimal.Blind.Lag
public import IsolationMonitoring.Monitoring.Optimal.CC.WindowFutures
public import IsolationMonitoring.Monitoring.Forget.Insert

/-!
# A lag-state counterexample to relative exactness

`mid` is `[writer, empty]`. `right` is `[writer, Probes.read 0 (0, 0)]`.
For `2 ≤ d`, `same_futures` proves that the inputs have the same futures under
`Admissible.stale d`. For `2 ≤ d` and any `I`, `lag_run_ne` proves that
`Lag.checker d I` has different runs on the inputs. For any `d` and `.si ≤ I`,
`not_distinguishable` proves that no `Admissible.stale d` continuation
distinguishes the inputs. For `2 ≤ d` and `.si ≤ I`, `not_exactRel` proves
that `Lag.checker d I` is not relatively exact for `Admissible.stale d`, and
`not_exact` proves that it is not exact for that class.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.Blind.ExactLimit

open History Staleness OnlineChecker
open Relation
open Optimal.CC.ManyKeys
open Optimal.Blind

/-- One writer of value `0` at key `0`. -/
def writer : Arrival ℕ ℕ := writeAt 0 (0, 0)

/-- An empty transaction after the writer in session `0`. -/
def empty : Arrival ℕ ℕ := ⟨0, Txn.nil⟩

/-- The writer followed by an empty transaction in the same session. -/
def mid : List (Arrival ℕ ℕ) := [writer, empty]

/-- The writer followed by a read of its value in the same session. -/
def right : List (Arrival ℕ ℕ) := [writer, Probes.read 0 (0, 0)]

private def Hm (w : List (Arrival ℕ ℕ)) : AbsHistory TxnId ℕ :=
  (ofTrace (mid ++ w)).toAbs

private def Hr (w : List (Arrival ℕ ℕ)) : AbsHistory TxnId ℕ :=
  (ofTrace (right ++ w)).toAbs

private def p : TxnId := ⟨0, 0⟩

private def n : TxnId := ⟨0, 1⟩

private lemma pushAt_length {α : Type} (L : List (List α)) (s : ℕ) (a : α) :
    (pushAt L s a).length = max L.length (s + 1) := by
  induction s generalizing L with
  | zero => cases L <;> simp [pushAt]
  | succ s ih =>
    cases L with
    | nil => simp [pushAt, ih]
    | cons l ls => simp [pushAt, ih]

private lemma sessions_length_append (l w : List (Arrival ℕ ℕ)) :
    (ofTrace (l ++ w)).sessions.length = (w.foldl add (ofTrace l)).sessions.length := by
  rw [ofTrace_append]

private lemma push_sessions_length {H H' : History ℕ ℕ}
    (h : H.sessions.length = H'.sessions.length) (a : Arrival ℕ ℕ) :
    (H.push a.sid a.txn).sessions.length = (H'.push a.sid a.txn).sessions.length := by
  simp only [History.push]
  rw [pushAt_length, pushAt_length, h]

private lemma same_sessions_length_fold (H H' : History ℕ ℕ)
    (h : H.sessions.length = H'.sessions.length) (w : List (Arrival ℕ ℕ)) :
    (w.foldl add H).sessions.length = (w.foldl add H').sessions.length := by
  induction w generalizing H H' with
  | nil => exact h
  | cons a w ih =>
    apply ih
    exact push_sessions_length h a

private lemma same_sessions_length (w : List (Arrival ℕ ℕ)) :
    (ofTrace (mid ++ w)).sessions.length = (ofTrace (right ++ w)).sessions.length := by
  rw [ofTrace_append, ofTrace_append]
  apply same_sessions_length_fold
  decide +kernel

private lemma base_session_zero :
    (ofTrace mid).session 0 = [writer.txn, Txn.nil] := by
  decide +kernel

private lemma base_session_zero_right :
    (ofTrace right).session 0 = [writer.txn, (Probes.read 0 (0, 0)).txn] := by
  decide +kernel

private lemma base_session_ne {s : ℕ} (hs : s ≠ 0) :
    (ofTrace mid).session s = [] ∧ (ofTrace right).session s = [] := by
  cases s with
  | zero => exact (hs rfl).elim
  | succ s =>
    rw [session_ofTrace, session_ofTrace]
    simp [mid, right, writer, empty, Optimal.CC.ManyKeys.writeAt]

private lemma base_session_length (s : ℕ) :
    ((ofTrace mid).session s).length = ((ofTrace right).session s).length := by
  by_cases hs : s = 0
  · subst s
    rfl
  · have h := base_session_ne hs
    rw [h.1, h.2]

private lemma session_length (w : List (Arrival ℕ ℕ)) (s : ℕ) :
    ((ofTrace (mid ++ w)).session s).length =
      ((ofTrace (right ++ w)).session s).length := by
  rw [session_ofTrace_append, session_ofTrace_append]
  simp only [List.length_append]
  rw [base_session_length]

private lemma txn_eq_of_ne (w : List (Arrival ℕ ℕ)) {t : TxnId} (ht : t ≠ n) :
    (ofTrace (mid ++ w)).txn t = (ofTrace (right ++ w)).txn t := by
  cases t with
  | mk s i =>
    simp only [History.txn, session_ofTrace_append, n] at ht ⊢
    by_cases hs : s = 0
    · subst s
      rw [base_session_zero, base_session_zero_right]
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => exact False.elim (ht rfl)
        | succ i =>
          rw [List.getD_append_right, List.getD_append_right]
          · simp
          · simp
          · simp
    · have h := base_session_ne hs
      rw [h.1, h.2]

private lemma so_eq (w : List (Arrival ℕ ℕ)) :
    (ofTrace (mid ++ w)).so = (ofTrace (right ++ w)).so := by
  funext a b
  simp only [History.so]
  by_cases h : a.sid = b.sid
  · simp only [h, true_and]
    congr 1
    rw [mem_def, mem_def]
    exact congrArg (fun m => b.idx < m) (session_length w b.sid)
  · simp [h]

private lemma ids_eq (w : List (Arrival ℕ ℕ)) :
    (ofTrace (mid ++ w)).ids = (ofTrace (right ++ w)).ids := by
  simp only [History.ids]
  congr 1
  · funext s
    exact congrArg (List.map (TxnId.mk s))
      (congrArg (fun m => List.range m) (session_length w s))
  · exact congrArg (fun m => List.range m) (same_sessions_length w)

private lemma last_write_eq_of_ne (w : List (Arrival ℕ ℕ)) (t : TxnId) :
    ∀ k, ((ofTrace (mid ++ w)).txn t).lastWrite k =
      ((ofTrace (right ++ w)).txn t).lastWrite k := by
  intro k
  by_cases ht : t = n
  · subst t
    change ((ofTrace (mid ++ w)).txn ⟨0, 1⟩).lastWrite k =
      ((ofTrace (right ++ w)).txn ⟨0, 1⟩).lastWrite k
    simp only [History.txn, session_ofTrace_append]
    rw [base_session_zero, base_session_zero_right]
    simp [Probes.read, Txn.lastWrite, Txn.bufAux, Txn.nil]
  · rw [txn_eq_of_ne w ht]

private lemma writer_eq (w : List (Arrival ℕ ℕ)) (k v : ℕ) :
    (ofTrace (mid ++ w)).writer? k v = (ofTrace (right ++ w)).writer? k v := by
  unfold History.writer?
  rw [ids_eq]
  congr 1
  funext t
  rw [last_write_eq_of_ne w t k]

private lemma resolve_eq (w : List (Arrival ℕ ℕ)) :
    (ofTrace (mid ++ w)).resolve = (ofTrace (right ++ w)).resolve := by
  funext kv
  simp only [History.resolve]
  rw [writer_eq]

private lemma writeKeys_eq (w : List (Arrival ℕ ℕ)) (t : TxnId) :
    ((ofTrace (mid ++ w)).txn t).writeKeys = ((ofTrace (right ++ w)).txn t).writeKeys := by
  by_cases ht : t = n
  · subst t
    change ((ofTrace (mid ++ w)).txn ⟨0, 1⟩).writeKeys =
      ((ofTrace (right ++ w)).txn ⟨0, 1⟩).writeKeys
    simp only [History.txn, session_ofTrace_append]
    rw [base_session_zero, base_session_zero_right]
    simp [Txn.nil, Probes.read, Txn.writeKeys, Op.writeKey?]
  · exact congrArg Txn.writeKeys (txn_eq_of_ne w ht)

private lemma mid_reads_n (w : List (Arrival ℕ ℕ)) :
    (Hm w).reads n = [] := by
  change ((ofTrace (mid ++ w)).txn n).extReads.filterMap (ofTrace (mid ++ w)).resolve = []
  change ((ofTrace (mid ++ w)).txn ⟨0, 1⟩).extReads.filterMap
    (ofTrace (mid ++ w)).resolve = []
  simp only [History.txn, session_ofTrace_append]
  rw [base_session_zero]
  simp [Txn.nil, Txn.extReads, Txn.extReadsAux]

private lemma abs_le (w : List (Arrival ℕ ℕ)) : Hm w ≤ Hr w := by
  refine ⟨?_, ?_, ?_⟩
  · change (ofTrace (mid ++ w)).so ≤ (ofTrace (right ++ w)).so
    intro a b hab
    rw [so_eq w] at hab
    exact hab
  · intro t k ht
    change k ∈ ((ofTrace (mid ++ w)).txn t).writeKeys at ht
    change k ∈ ((ofTrace (right ++ w)).txn t).writeKeys
    simpa only [writeKeys_eq w t] using ht
  · intro t
    by_cases ht : t = n
    · subst t
      rw [mid_reads_n]
      exact List.nil_sublist _
    · simp only [Hm, Hr, History.toAbs_reads]
      rw [txn_eq_of_ne w ht, resolve_eq w]

private lemma so_pn (w : List (Arrival ℕ ℕ)) : (Hm w).so p n := by
  change (ofTrace (mid ++ w)).so ⟨0, 0⟩ ⟨0, 1⟩
  simp only [History.so]
  refine ⟨by simp, by omega, ?_⟩
  rw [mem_def, session_ofTrace_append, base_session_zero]
  simp

private lemma so_to_n (w : List (Arrival ℕ ℕ)) {a : TxnId} (h : (Hr w).so a n) : a = p := by
  change (ofTrace (right ++ w)).so a ⟨0, 1⟩ at h
  rcases h with ⟨hs, hi, hm⟩
  cases a with
  | mk s i =>
    have hs' : s = 0 := by simpa [p, n] using hs
    subst s
    cases i with
    | zero => rfl
    | succ i =>
      simp at hi

private lemma reads_eq_of_ne (w : List (Arrival ℕ ℕ)) {t : TxnId} (ht : t ≠ n) :
    (Hr w).reads t = (Hm w).reads t := by
  simp only [Hr, Hm, History.toAbs_reads, txn_eq_of_ne w ht, resolve_eq w]

private lemma writer_p (w : List (Arrival ℕ ℕ))
    (hd : (ofTrace (right ++ w)).Differentiated) :
    (ofTrace (right ++ w)).writer? 0 0 = some p := by
  apply (writer?_eq_some_iff hd).mpr
  constructor
  · change (0 : ℕ) < ((ofTrace (right ++ w)).session 0).length
    rw [session_ofTrace_append, base_session_zero_right]
    simp
  · change ((ofTrace (right ++ w)).txn ⟨0, 0⟩).lastWrite 0 = some 0
    simp only [History.txn, session_ofTrace_append]
    rw [base_session_zero_right]
    rw [List.getD_append _ _ _ _ (by simp)]
    decide +kernel

private lemma rel_to_n (w : List (Arrival ℕ ℕ))
    (hd : (ofTrace (right ++ w)).Differentiated) {a : TxnId} (h : (Hr w).rel a n) :
    a = p := by
  rcases h with h | h
  · exact so_to_n w h
  · rw [AbsHistory.wr_iff] at h
    obtain ⟨k, hk⟩ := h
    have hread : (Hr w).reads n = [(0, p)] := by
      change ((ofTrace (right ++ w)).txn ⟨0, 1⟩).extReads.filterMap
        (ofTrace (right ++ w)).resolve = _
      simp only [History.txn, session_ofTrace_append]
      rw [base_session_zero_right]
      simp [Probes.read, Txn.extReads, Txn.extReadsAux, History.resolve, writer_p w hd]
    rw [AbsHistory.wrK] at hk
    rw [hread] at hk
    have he := List.mem_singleton.mp hk
    cases he
    rfl

private lemma no_write_n (w : List (Arrival ℕ ℕ)) (k : ℕ) : ¬ (Hr w).Writes n k := by
  change k ∉ ((ofTrace (right ++ w)).txn n).writeKeys
  change k ∉ ((ofTrace (right ++ w)).txn ⟨0, 1⟩).writeKeys
  simp only [History.txn, session_ofTrace_append]
  rw [base_session_zero_right]
  simp [Txn.writeKeys, Probes.read, Op.writeKey?]

private lemma rel_n_old (w : List (Arrival ℕ ℕ)) {b : TxnId}
    (h : (Hr w).rel n b) : (Hm w).rel p b := by
  rcases h with h | h
  · left
    change (ofTrace (mid ++ w)).so p b
    change (ofTrace (right ++ w)).so n b at h
    rcases h with ⟨hs, hi, hmemb⟩
    have hs' : b.sid = 0 := by simpa [n] using hs.symm
    have hi' : 0 < b.idx := by simpa [n] using Nat.lt_trans (by decide : 0 < 1) hi
    refine ⟨hs'.symm, hi', ?_⟩
    change b.idx < ((ofTrace (mid ++ w)).session b.sid).length
    rw [session_length w b.sid]
    exact hmemb
  · obtain ⟨k, hk⟩ := AbsHistory.wr_iff.mp h
    exact False.elim (no_write_n w k (History.toAbs_writes_of_wrK hk))

private lemma co_map_edge (co : TxnId → TxnId → Prop) (hco : IsStrictTotalOrder TxnId co)
    {D : TxnId → Prop}
    (hDp : ∀ a, D a → co a p ∨ a = p)
    (hDr : ∀ a, co a p ∨ a = p → D a)
    {a b : TxnId} (hab : Forget.insertAt co n D a b) :
    ReflTransGen co (if a = n then p else a) (if b = n then p else b) := by
  by_cases ha : a = n
  · subst a
    by_cases hb : b = n
    · subst b
      exact False.elim (Forget.not_insertAt_self hab)
    · rw [Forget.insertAt_left hb] at hab
      have hpb : co p b := by
        by_cases hp : co p b
        · exact hp
        by_cases hbp : co b p
        · exact False.elim (hab (hDr b (Or.inl hbp)))
        · exact False.elim (hab (hDr b
            (Or.inr (Std.Trichotomous.trichotomous p b hp hbp).symm)))
      simpa [hb] using (ReflTransGen.single hpb)
  · by_cases hb : b = n
    · subst b
      rw [Forget.insertAt_right ha] at hab
      rcases hDp a hab with h | rfl
      · simpa [ha] using (ReflTransGen.single h)
      · simpa [ha] using (ReflTransGen.refl : ReflTransGen co p p)
    · simpa [ha, hb] using (ReflTransGen.single ((Forget.insertAt_of_ne ha hb).mp hab))

private lemma co_map_path (co : TxnId → TxnId → Prop) (hco : IsStrictTotalOrder TxnId co)
    {D : TxnId → Prop}
    (hDp : ∀ a, D a → co a p ∨ a = p)
    (hDr : ∀ a, co a p ∨ a = p → D a)
    {a b : TxnId} (hab : ReflTransGen (Forget.insertAt co n D) a b) :
    ReflTransGen co (if a = n then p else a) (if b = n then p else b) :=
  ReflTransGen.lift' (fun x => if x = n then p else x)
    (fun _ _ hxy => co_map_edge co hco hDp hDr hxy) _ _ hab

private lemma writes_transfer (w : List (Arrival ℕ ℕ)) {t : TxnId} {k : ℕ}
    (h : (Hr w).Writes t k) : (Hm w).Writes t k := by
  change k ∈ ((ofTrace (right ++ w)).txn t).writeKeys at h
  change k ∈ ((ofTrace (mid ++ w)).txn t).writeKeys
  rw [writeKeys_eq w t]
  exact h

private lemma read_writer_ne_n (w : List (Arrival ℕ ℕ)) {t₃ t₁ : TxnId} {j k : ℕ}
    (hread : ((Hr w).reads t₃)[j]? = some (k, t₁)) : t₁ ≠ n := by
  intro he
  subst t₁
  have hmem : (k, n) ∈ (Hr w).reads t₃ := List.mem_of_getElem? hread
  change (k, n) ∈ (ofTrace (right ++ w)).toAbs.reads t₃ at hmem
  obtain ⟨v, hv, hw⟩ := History.mem_toAbs_reads.mp hmem
  have hlast := History.lastWrite_of_writer? hw
  exact no_write_n w k (Txn.writes_of_lastWrite hlast)

private lemma rel_of_ne (w : List (Arrival ℕ ℕ)) {a b : TxnId} (hb : b ≠ n)
    (h : (Hr w).rel a b) : (Hm w).rel a b := by
  change (ofTrace (right ++ w)).so a b ∨ (ofTrace (right ++ w)).toAbs.wr a b at h
  change (ofTrace (mid ++ w)).so a b ∨ (ofTrace (mid ++ w)).toAbs.wr a b
  rcases h with h | h
  · change (ofTrace (right ++ w)).so a b at h
    apply Or.inl
    rw [← so_eq w] at h
    exact h
  · change (ofTrace (right ++ w)).toAbs.wr a b at h
    apply Or.inr
    change a ∈ ((Hr w).reads b).map Prod.snd at h
    change a ∈ ((Hm w).reads b).map Prod.snd
    rw [reads_eq_of_ne w hb] at h
    exact h

private lemma insert_down (co : TxnId → TxnId → Prop) (hco : IsStrictTotalOrder TxnId co) :
    ∀ a b, co a b → (co b p ∨ b = p) → co a p ∨ a = p := by
  intro a b hab hb
  rcases hb with hb | rfl
  · exact Or.inl (hco.toIsStrictOrder.toIsTrans.trans _ _ _ hab hb)
  · exact Or.inl hab

private lemma co_order (w : List (Arrival ℕ ℕ)) {I : Level} (hi : .si ≤ I)
    (hm : ofTrace (mid ++ w) ⊨ I) (hd : (ofTrace (right ++ w)).Differentiated) :
    ofTrace (right ++ w) ⊨ I := by
  obtain ⟨co, hco⟩ := hm
  let D : TxnId → Prop := fun a => co a p ∨ a = p
  have hD : ∀ a b, co a b → D b → D a := by
    intro a b hab hb
    exact insert_down co hco.strictTotal a b hab hb
  have hDp : ∀ a, D a → co a p ∨ a = p := by
    intro a ha
    exact ha
  have hDr : ∀ a, co a p ∨ a = p → D a := by
    intro a ha
    exact ha
  have hpn : co p n := hco.rel_le _ _ (by exact Or.inl (so_pn w))
  let co' : TxnId → TxnId → Prop := Forget.insertAt co n D
  have hst : IsStrictTotalOrder TxnId co' := by
    exact Forget.isStrictTotalOrder_insertAt hco.strictTotal hD
  have hrel : ∀ a, (Hr w).rel a n → D a := by
    intro a ha
    obtain rfl := rel_to_n w hd ha
    exact Or.inr rfl
  have hle : (Hr w).rel ≤ co' := by
    intro a b hab
    by_cases hb : b = n
    · subst b
      have ha : a ≠ n := by
        intro he
        have hap := rel_to_n w hd hab
        have hnp : (n : TxnId) = p := he ▸ hap
        exact (by decide : (n : TxnId) ≠ p) hnp
      exact (Forget.insertAt_right ha).mpr (hrel a hab)
    · by_cases ha : a = n
      · subst a
        have hmid : (Hm w).rel n b := rel_of_ne w hb hab
        have hnb : co n b := hco.rel_le _ _ hmid
        apply (Forget.insertAt_left hb).mpr
        intro hdb
        rcases hdb with hbp | rfl
        · exact hco.strictTotal.toIsStrictOrder.irrefl n
            (hco.strictTotal.toIsStrictOrder.toIsTrans.trans _ _ _ hnb
              (hco.strictTotal.toIsStrictOrder.toIsTrans.trans _ _ _ hbp hpn))
        · exact hco.strictTotal.toIsStrictOrder.irrefl n
            (hco.strictTotal.toIsStrictOrder.toIsTrans.trans _ _ _ hnb hpn)
      · exact (Forget.insertAt_of_ne ha hb).mpr (hco.rel_le _ _ (rel_of_ne w hb hab))
  have to_p : ∀ {a : TxnId}, a ≠ n → a ≠ p → co' a n → co' a p := by
    intro a ha hn h
    have hda : D a := (Forget.insertAt_right ha).mp h
    rcases hda with hca | rfl
    · exact (Forget.insertAt_of_ne ha (by decide : p ≠ n)).mpr hca
    · exact False.elim (hn rfl)
  have hax : ∀ t₃ j k t₁ t₂, ((Hr w).reads t₃)[j]? = some (k, t₁) →
      t₂ ≠ t₁ → (Hr w).Writes t₂ k →
        I.premise (Hr w) co' t₂ t₃ j → co' t₂ t₁ := by
    intro t₃ j k t₁ t₂ hread hne hwr hp
    have ht₁ : t₁ ≠ n := read_writer_ne_n w hread
    have htn : t₂ ≠ n := by
      intro e
      subst t₂
      exact no_write_n w k hwr
    have hwrite : (Hm w).Writes t₂ k := writes_transfer w hwr
    by_cases ht : t₃ = n
    · subst t₃
      have hrelread : (Hr w).reads n = [(0, p)] := by
        change ((ofTrace (right ++ w)).txn ⟨0, 1⟩).extReads.filterMap
          (ofTrace (right ++ w)).resolve = _
        simp only [History.txn, session_ofTrace_append]
        rw [base_session_zero_right]
        simp [Probes.read, Txn.extReads, Txn.extReadsAux, History.resolve, writer_p w hd]
      rw [hrelread] at hread
      cases j with
      | succ j => simp at hread
      | zero =>
        have hpair : (0, p) = (k, t₁) := by simpa using hread
        cases hpair
        have hIcases : I = .si ∨ I = .ser := by
          cases I <;> simp_all [Level.le_def, Level.rank]
        rcases hIcases with rfl | rfl
        · rcases hp with ⟨u, hu, huv⟩ | ⟨u, y, hu, huv, hwu, hwy⟩
          · have hup : u = p := rel_to_n w hd huv
            subst u
            rcases Relation.reflTransGen_iff_eq_or_transGen.mp hu with rfl | hu
            · exact False.elim (hne rfl)
            · rw [Relation.transGen_eq_self] at hu
              exact hu
          · exact False.elim (no_write_n w y hwy)
        · exact to_p htn hne hp
    · have hread_old : ((Hm w).reads t₃)[j]? = some (k, t₁) := by
        simpa [reads_eq_of_ne w ht] using hread
      have hpold : I.premise (Hm w) co t₂ t₃ j := by
        have hIcases : I = .si ∨ I = .ser := by
          cases I <;> simp_all [Level.le_def, Level.rank]
        rcases hIcases with rfl | rfl
        · rcases hp with ⟨u, hu, huv⟩ | ⟨u, y, hu, huv, hwu, hwy⟩
          · refine Or.inl ⟨if u = n then p else u, ?_, ?_⟩
            · have hpath := co_map_path co hco.strictTotal hDp hDr hu
              simpa only [ite_eq_right htn] using hpath
            · by_cases hu_n : u = n
              · subst u
                exact rel_n_old w huv
              · simpa [hu_n] using rel_of_ne w ht huv
          · have hun : u ≠ n := by
              intro e
              subst u
              exact no_write_n w y hwu
            refine Or.inr ⟨u, y, ?_, ?_, writes_transfer w hwu, writes_transfer w hwy⟩
            · have hpath := co_map_path co hco.strictTotal hDp hDr hu
              simpa [htn, hun] using hpath
            · exact (Forget.insertAt_of_ne hun ht).mp huv
        · have hser : co' t₂ t₃ := Level.premise_mono hle (Level.le_ser .ser) hp
          exact (Forget.insertAt_of_ne htn ht).mp hser
      have hcoedge := hco.ax t₃ j k t₁ t₂ hread_old hne hwrite hpold
      exact (Forget.insertAt_of_ne htn ht₁).mpr hcoedge
  exact ⟨co', hst, hle, hax⟩

/-- For every `d : ℕ`, the input `mid` belongs to `Admissible.stale d`. -/
theorem mid_stale (d : ℕ) : Admissible.stale d mid := by
  refine ⟨by decide, ?_⟩
  exact OnlineChecker.fresh_of_extReads_eq_nil (by
    intro a ha
    simp [mid] at ha
    rcases ha with rfl | rfl <;> rfl)

/-- For every `d : ℕ`, the input `[writer]` belongs to `Admissible.stale d`. -/
theorem writer_stale (d : ℕ) : Admissible.stale d [writer] := by
  refine ⟨by decide, ?_⟩
  exact OnlineChecker.fresh_of_extReads_eq_nil (by
    intro a ha
    rw [List.mem_singleton.mp ha]
    rfl)

/-- For `1 ≤ d`, the input `right` belongs to `Admissible.stale d`. -/
theorem right_stale {d : ℕ} (hd : 1 ≤ d) : Admissible.stale d right := by
  change Admissible.stale d ([writer] ++ [⟨0, ⟨[.read 0 0]⟩⟩])
  rw [Staleness.stale_append_read_iff]
  refine ⟨writer_stale d, ?_⟩
  have hv : Staleness.versions [writer] 0 = [0] := by
    decide +kernel
  rw [hv]
  cases d with
  | zero => omega
  | succ d => simp

/-- The lag checker reaches different states on the two inputs at depth at least two. -/
theorem lag_run_ne {d : ℕ} (hd : 2 ≤ d) (I : Level) :
    (Optimal.Blind.Lag.checker d I).run mid ≠
      (Optimal.Blind.Lag.checker d I).run right := by
  intro h
  have ho := congrArg (fun s => s.2.observed) h
  have hmid : (((0, 0) : Version), ((0, 0) : Version)) ∉
      ((Optimal.Blind.Lag.checker d I).run mid).2.observed := by
    rw [show mid = [writer] ++ [empty] by rfl, OnlineChecker.run_concat]
    change (((0, 0) : Version), ((0, 0) : Version)) ∉
      (Optimal.Blind.Lag.advance ((Optimal.Blind.Lag.checker d I).run [writer]).2 0
        (Optimal.Blind.Lag.reads ((Optimal.Blind.Lag.checker d I).run [writer]).1 Txn.nil)
        Txn.nil.writeKeys.toFinset).observed
    have hR :
        Optimal.Blind.Lag.reads ((Optimal.Blind.Lag.checker d I).run [writer]).1 Txn.nil = ∅ := by
      simp [Optimal.Blind.Lag.reads, Txn.nil, Txn.extReads, Txn.extReadsAux]
    rw [hR]
    have hW : (Txn.nil : Txn ℕ ℕ).writeKeys.toFinset = (∅ : Finset ℕ) := by rfl
    rw [hW]
    simp [OnlineChecker.run, Optimal.Blind.Lag.checker, Optimal.Blind.Lag.advance,
      Optimal.Blind.Lag.record, Optimal.Blind.Lag.reads, Optimal.Blind.Lag.rename,
      Optimal.Blind.State.empty, CC.Window.slide, writer, writeAt, Txn.writeKeys,
      Txn.writes, Op.writeKey?]
  have hright : (((0, 0) : Version), ((0, 0) : Version)) ∈
      ((Optimal.Blind.Lag.checker d I).run right).2.observed := by
    simp [OnlineChecker.run, Optimal.Blind.Lag.checker,
      Optimal.Blind.State.empty, Optimal.Blind.Lag.advance,
      Optimal.Blind.Lag.record, Optimal.Blind.Lag.reads,
      Optimal.Blind.Lag.rename, Optimal.Blind.Lag.shift,
      Optimal.Blind.State.past, CC.Window.slide, writer, right,
      writeAt, Probes.read, Txn.extReads, Txn.extReadsAux,
      Txn.writeKeys, Txn.writes, Op.writeKey?]
    constructor
    · rfl
    · omega
  exact hmid (ho ▸ hright)

/-- For `2 ≤ d`, `mid` and `right` have the same futures under
`Admissible.stale d`. -/
theorem same_futures {d : ℕ} (hd : 2 ≤ d) :
    SameFutures (Admissible.stale d) mid right := by
  apply Optimal.CC.Window.sameFutures_of_versions
    (mid_stale d) (right_stale (by omega))
  intro k
  have he : empty.txn.lastWrite k = none := by
    change Txn.bufAux (fun x => none) [] k = none
    rfl
  have hr : (Probes.read 0 (0, 0)).txn.lastWrite k = none := by
    simp [Probes.read, Txn.lastWrite, Txn.bufAux]
  simp [mid, right, Staleness.versions, writer, he, hr]

/-- Both inputs satisfy every level from Snapshot Isolation to Serializability. -/
theorem sat_levels {I : Level} (hi : .si ≤ I) :
    ofTrace mid ⊨ I ∧ ofTrace right ⊨ I := by
  have hI : I = .si ∨ I = .ser := by
    cases I <;> simp_all [Level.le_def, Level.rank]
  have hl := mid_stale 1
  have hr := right_stale (d := 1) (by omega)
  rcases hI with rfl | rfl <;>
    exact ⟨Staleness.sat_of_fresh_one _ hl.1.1 hl.2,
      Staleness.sat_of_fresh_one _ hr.1.1 hr.2⟩

/-- For `2 ≤ d` and `.si ≤ I`, `mid` and `right` belong to `Admissible.stale d`,
both traces satisfy `I`, they have the same `Admissible.stale d` futures, and
`Lag.checker d I` has different runs on them. -/
theorem pair_data {d : ℕ} (hd : 2 ≤ d) {I : Level} (hi : .si ≤ I) :
    Admissible.stale d mid ∧ Admissible.stale d right ∧
      ofTrace mid ⊨ I ∧ ofTrace right ⊨ I ∧
      SameFutures (Admissible.stale d) mid right ∧
      (Optimal.Blind.Lag.checker d I).run mid ≠
        (Optimal.Blind.Lag.checker d I).run right := by
  exact ⟨mid_stale d, right_stale (by omega), (sat_levels hi).1,
    (sat_levels hi).2, same_futures hd, lag_run_ne hd I⟩

/-- The two inputs are not distinguishable at any level from Snapshot Isolation to Serializability.
The statement uses all admissible continuations with the same arrival staleness bound. -/
theorem not_distinguishable {d : ℕ} {I : Level} (hi : .si ≤ I) :
    ¬ Distinguishable I (Admissible.stale d) mid right := by
  rintro ⟨w, hmw, hrw, hne⟩
  have hdr : (ofTrace (right ++ w)).Differentiated := hrw.1.1
  have he : ofTrace (mid ++ w) ⊨ I ↔ ofTrace (right ++ w) ⊨ I := by
    constructor
    · intro hleft
      exact co_order w hi hleft hdr
    · intro hright
      exact AbsHistory.Sat.of_le (abs_le w) hright
  exact hne he

/-- The lag checker is not relatively exact on the stale inputs at depth at least two. -/
theorem not_exactRel {d : ℕ} (hd : 2 ≤ d) {I : Level} (hi : .si ≤ I) :
    ¬ (Optimal.Blind.Lag.checker d I).ExactRel I (Admissible.stale d)
      (Admissible.stale d) := by
  intro he
  rcases pair_data hd hi with ⟨hl, hr, _, _, hs, hn⟩
  exact not_distinguishable hi (he mid right hl hr hs hn)

/-- The lag checker is not exact on the stale inputs at depth at least two. -/
theorem not_exact {d : ℕ} (hd : 2 ≤ d) {I : Level} (hi : .si ≤ I) :
    ¬ (Optimal.Blind.Lag.checker d I).Exact I (Admissible.stale d)
      (Admissible.stale d) := by
  intro he
  exact not_exactRel hd hi (he.exactRel)

end IsolationMonitoring.Optimal.Blind.ExactLimit
