module

public import IsolationMonitoring.Monitoring.Optimal.CC.WindowTags

/-!
# Independent tags with a limit on the number of values

Use `m` source keys with `w` versions each. Only the first `c` source versions
send signals. Each of the `m` target keys and each signal key then needs only
`c` values. Each reader can select any subset of the `c * m` links.

`needsBits_limited` gives the bound for any such choice of `c`.
`needsBits_valueTags` uses the largest choice that fits the value limit.
-/

@[expose] public section

namespace IsolationMonitoring.Optimal.CC.Window

open OnlineChecker History

namespace Tags

variable {m w n c : ℕ}

/-- All links whose source number is below `c`. -/
def limitedLinks (m w c : ℕ) :=
  (links m w).filter fun t => (number t.1).val < c

/-- A choice of one bit per source number, target key and reader index. -/
abbrev Choices (c m n : ℕ) := (Fin c × Fin m) × Fin n → Bool

/-- Use a choice only at the selected sources. -/
def expand (w : ℕ) (R : Choices c m n) (p : Link m w × Fin n) :=
  if h : (number p.1.1).val < c then R ((⟨_, h⟩, p.1.2), p.2) else false

/-- All source writes, then the blocks with a source number below `c`. -/
def limited (w : ℕ) (R : Choices c m n) :=
  prefixFrom c (expand w R) (limitedLinks m w c)

private theorem below (t : Link m w) (ht : t ∈ limitedLinks m w c) :
    (number t.1).val < c :=
  of_decide_eq_true (List.mem_filter.mp ht).2

private theorem nodup : (limitedLinks m w c).Nodup :=
  (List.nodup_dedup _).filter _

/-- Recover a link from its source number and target index. -/
def linkAt (hc : c ≤ m * w) (i : Fin c) (j : Fin m) : Link m w :=
  (finProdFinEquiv.symm ⟨i.val, i.isLt.trans_le hc⟩, j)

/-- For each of the first `c ≤ m * w` sources, the common probe is admissible
at depth `w + 1` and tests the selected bit. -/
theorem sat_limited_iff (hc : c ≤ m * w) (R : Choices c m n) (i : Fin c)
    (j : Fin m) (r : Fin n) :
    Admissible.stale (w + 1) (limited w R ++ probeFrom c (linkAt hc i j) r) ∧
      (ofTrace (limited w R ++ probeFrom c (linkAt hc i j) r) ⊨ .cc ↔
        R ((i, j), r) = false) := by
  have hn : (number (linkAt hc i j).1).val = i.val := by
    simp [number, pack, linkAt, Nat.mod_add_div]
  have hlt : (number (linkAt hc i j).1).val < c := hn.trans_lt i.isLt
  have ht : linkAt hc i j ∈ limitedLinks m w c :=
    List.mem_filter.mpr ⟨mem_link _, decide_eq_true hlt⟩
  have he : expand w R (linkAt hc i j, r) = R ((i, j), r) := by
    unfold expand
    rw [dite_eq_left hlt, show (⟨_, hlt⟩ : Fin c) = i from Fin.ext hn]
    rfl
  exact he ▸ sat_prefix_iff (expand w R) nodup below hc ht r

private theorem separate (hc : c ≤ m * w) (R R' : Choices c m n) (he : R ≠ R') :
    Distinguishable .cc (Admissible.stale (w + 1)) (limited w R) (limited w R') := by
  obtain ⟨⟨⟨i, j⟩, r⟩, h⟩ := Function.ne_iff.mp he
  obtain ⟨ha, hs⟩ := sat_limited_iff hc R i j r
  obtain ⟨ha', hs'⟩ := sat_limited_iff hc R' i j r
  refine ⟨_, ha, ha', ?_⟩
  rw [hs, hs']
  cases e : R ((i, j), r) <;> cases e' : R' ((i, j), r) <;> simp_all

end Tags

/-- Use `3 * m ≤ K` keys and `w + 1 ≤ d`. The `w` values per source key and
the `c ≤ m * w` values per target or signal key must fit below `V`.
Reserve `m * w + c * m ≤ S` writers. On the bounded inputs each checker correct
for CC on all of `Admissible.stale d` needs one bit per remaining session and
link. The probes may exceed the session and value limits on the prefixes. -/
theorem needsBits_limited (d K V S m w c : ℕ) (hk : 3 * m ≤ K) (hd : w + 1 ≤ d)
    (hw : w ≤ V) (hv : c ≤ V) (hc : c ≤ m * w) (hs : Tags.reserve m w c ≤ S) :
    NeedsBits .cc (Admissible.stale d)
      (fun l => Admissible.stale d l ∧ NamesBelow S K V l)
      (c * m * (S - Tags.reserve m w c)) := by
  let n := S - Tags.reserve m w c
  apply NeedsBits.of_distinguishable_card (fun R : Tags.Choices c m n => Tags.limited w R)
  · intro R
    exact ⟨(Tags.stale_prefix _ Tags.nodup Tags.below).mono hd,
      (Tags.names_prefix _ Tags.below hw hv).mono (Nat.add_sub_of_le hs).le hk le_rfl⟩
  · intro R R' h
    obtain ⟨u, hl, hr, hh⟩ := Tags.separate hc R R' h
    exact ⟨u, hl.mono hd, hr.mono hd, hh⟩
  · simp [Tags.Choices, n]

/-- The number of source versions that can send signals within the value limit. -/
def active (d K V : ℕ) := min V (K / 3 * (d - 1))

/-- The session indices reserved for the source writers and the active links. -/
def valueWriters (d K V : ℕ) := Tags.reserve (K / 3) (d - 1) (active d K V)

/-- One choice per active link and available reader index. -/
def valueTags (d K V S : ℕ) := active d K V * (K / 3) * (S - valueWriters d K V)

/-- For `2 ≤ d ≤ V` and enough session indices for the reserved writers, every
checker correct for CC on all of `Admissible.stale d` needs at least `valueTags`
bits on the admissible inputs with `NamesBelow S K V`. -/
theorem needsBits_valueTags (d K V S : ℕ) (hd : 2 ≤ d) (hv : d ≤ V)
    (hs : valueWriters d K V ≤ S) :
    NeedsBits .cc (Admissible.stale d)
      (fun l => Admissible.stale d l ∧ NamesBelow S K V l) (valueTags d K V S) :=
  needsBits_limited d K V S (K / 3) (d - 1) (active d K V) (by omega) (by omega)
    (by omega) (min_le_left _ _) (min_le_right _ _) hs

end IsolationMonitoring.Optimal.CC.Window
