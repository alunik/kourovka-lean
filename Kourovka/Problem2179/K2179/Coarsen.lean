import K2179.Update
import K2179.Spacing

/-!
# Coarsening a grid by a guarded selection

Each old tile belongs to a unique new tile. Its interior cannot contain a
new cut, because every new cut is an old cut. The two chosen children
in each new tile can be assigned letters by an oriented parent window.
The result is still a finite window rule on the old midpoints.
-/

namespace K2179.Spacing.Selection

open K2179.Recurrence K2179.Selectors K2179.Stages
open K2179.Letters (Letter)
noncomputable section

variable {P : ℤ → Prop} {r R : ℕ} {D : ℝ} {G : Grid}
variable (L : Selection P D)

/-- Membership is strict, so a new cut itself has no owner. -/
def Contains (m : ℤ) (j : L.ParentId) : Prop := L.start j < m ∧ m < L.stop j

theorem contains_unique {m : ℤ} {j k : L.ParentId}
    (hj : L.Contains m j) (hk : L.Contains m k) : j = k := by
  unfold Contains at hj hk
  rcases next_cases (L.next j) (L.next k) with h | h | h
  · omega
  · omega
  · apply Subtype.ext
    unfold start stop at h
    omega

/-- Find the last cut strictly before m. The next cut lies strictly after
m whenever m is not a cut. -/
theorem contains_of_not_cut {m : ℤ} (hm : ¬ L.Q m) : ∃ j, L.Contains m j := by
  classical
  obtain ⟨B, _, frequent⟩ := L.cuts.frequent
  obtain ⟨a, _, ha, hqa⟩ := frequent (m - B)
  let S := (Finset.Ico a m).filter L.Q
  have hS : S.Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hqa⟩⟩
  let x := S.max' hS
  have hx : x ∈ Finset.Ico a m ∧ L.Q x := Finset.mem_filter.mp (S.max'_mem hS)
  obtain ⟨hax, hxm⟩ := Finset.mem_Ico.mp hx.1
  obtain ⟨y, hy⟩ := L.cuts.frequent.has_next hx.2
  have hmy : m < y := by
    have hxy := hy.2.2.1
    have hne : y ≠ m := fun h => hm (h ▸ hy.2.1)
    by_contra! hn
    have hyS : y ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hy.2.1⟩
    exact (not_lt_of_ge (S.le_max' _ hyS)) hxy
  obtain ⟨j, he, hf⟩ := L.parent_of_next hy
  exact ⟨j, he.symm ▸ hxm, hf.symm ▸ hmy⟩

/-- Totalize the unique midpoint map by fixing points on new cuts.
No old midpoint is a new cut. -/
def parentOf (m : ℤ) : ℤ := by
  classical
  exact if h : ∃ j, L.Contains m j then h.choose.val else m

theorem parentOf_eq {m : ℤ} {j : L.ParentId} (h : L.Contains m j) :
    L.parentOf m = j.val := by
  classical
  have hex : ∃ k, L.Contains m k := ⟨j, h⟩
  simp only [parentOf, dite_eq_left hex]
  exact congrArg Subtype.val (L.contains_unique hex.choose_spec h)

theorem old_contained {m d : ℤ} (h : Next P (m-d) (m+d)) :
    ∃ j : L.ParentId, L.parentOf m = j.val ∧ L.start j ≤ m-d ∧ m+d ≤ L.stop j := by
  have hlt := h.2.2.1
  have hn : ¬ L.Q m := fun hm => h.2.2.2 m (by omega) (by omega) (L.sub m hm)
  obtain ⟨j, hj⟩ := L.contains_of_not_cut hn
  refine ⟨j, L.parentOf_eq hj, ?_, ?_⟩
  · exact le_of_not_gt fun hl =>
      h.2.2.2 _ hl (by linarith [hj.1]) (L.sub _ (L.next j).1)
  · exact le_of_not_gt fun hu =>
      h.2.2.2 _ (by linarith [hj.2]) hu (L.sub _ (L.next j).2.1)

theorem centre_inside (i : L.Index) : L.Contains (L.centre i) i.1 := by
  have hm := L.margins i
  have hw := L.width_pos i
  have hg := L.guard_pos
  unfold lo hi at hm
  unfold Contains
  omega

theorem parentOf_centre (i : L.Index) : L.parentOf (L.centre i) = i.1.val :=
  L.parentOf_eq (L.centre_inside i)

theorem groups (t : Tiling G P r R) (n : ℤ) :
    ∃ d, Next L.Q (L.parentOf (G.tile n) - d) (L.parentOf (G.tile n) + d) ∧
      L.parentOf (G.tile n) - d ≤ 2*n ∧ 2*n + 2 ≤ L.parentOf (G.tile n) + d := by
  obtain ⟨d, hd, hl, hu⟩ := t.centres n
  obtain ⟨j, e, hj, hk⟩ := L.old_contained hd
  rw [e]
  exact ⟨L.radius j, L.next j, hj.trans hl, hu.trans hk⟩

/-! ## Locality after changing the direction of each unit -/

variable {α : Type*}

def ByWindow (f : ℤ → α) : Prop :=
  ∃ n : ℕ, ∀ m m' : ℤ,
    word ternary n ⟨m, ternary m⟩ = word ternary n ⟨m', ternary m'⟩ → f m = f m'

private theorem flip_sign (p : ℤ) (a : Bool) (i : ℤ) :
    sign ternary ⟨p, !a⟩ i = !(sign ternary ⟨p, a⟩ (-i)) := by
  cases a <;> simp [Selectors.sign, sub_eq_add_neg]

private theorem flip_words {n : ℕ} {x y : ℤ} {a b : Bool}
    (h : word ternary n ⟨x, a⟩ = word ternary n ⟨y, b⟩) :
    word ternary n ⟨x, !a⟩ = word ternary n ⟨y, !b⟩ := by
  obtain ⟨hp, hs⟩ := word_eq.mp h
  refine word_eq.mpr ⟨hp, ?_⟩
  intro i hi
  rw [flip_sign, flip_sign, hs (-i) (by omega)]

private theorem aligned_words {n : ℕ} {x y : ℤ} {a b c d : Bool}
    (h : word ternary n ⟨x, a⟩ = word ternary n ⟨y, b⟩)
    (he : c = a ↔ d = b) :
    word ternary n ⟨x, c⟩ = word ternary n ⟨y, d⟩ := by
  by_cases hc : c = a
  · rw [hc, he.mp hc]
    exact h
  · have hn (u v : Bool) (hu : u ≠ v) : u = !v := by
      cases u <;> cases v <;> first | rfl | exact (hu rfl).elim
    rw [hn c a hc, hn d b (mt he.mpr hc)]
    exact flip_words h

/-- Read a tile window in any prescribed pair of comparison directions. -/
theorem tile_windows (t : Tiling G P r R) (s : ℕ) :
    ∃ k : ℕ, ∀ (n m : ℤ) (a b : Bool),
      word ternary k ⟨2*n+1, a⟩ = word ternary k ⟨2*m+1, b⟩ →
      word ternary s ⟨G.tile n, a⟩ = word ternary s ⟨G.tile m, b⟩ := by
  obtain ⟨k, hk⟩ := t.centred_windows s
  refine ⟨k, ?_⟩
  intro n m a b h
  cases a
  · have hh := (hk n m (!b) (flip_words h)).2
    simpa using flip_words hh
  · exact (hk n m b h).2

/-- At new occurrences the sign of the old midpoint tells us whether
to switch both units back to their old comparison directions. -/
theorem change_rule (t : Tiling G P r R) (B : Change) (hf : ByWindow B.fill) :
    ∃ k, ∀ n m, word ternary k (occurs (B.next G) n) = word ternary k (occurs (B.next G) m) →
      G.letter n = G.letter m ∧ B.fill (G.tile n) = B.fill (G.tile m) ∧
      B.matching (G.tile n) = B.matching (G.tile m) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨k, hk⟩ := tile_windows t s
  refine ⟨max k R, ?_⟩
  intro n m h
  let a := B.pos (G.tile n)
  let b := B.pos (G.tile m)
  change word ternary (max k R) ⟨2*n+1, a⟩ = word ternary (max k R) ⟨2*m+1, b⟩ at h
  have hu := hk n m a b (word_shrink h (le_max_left _ _))
  have he : ternary (G.tile n) = a ↔ ternary (G.tile m) = b := by
    have h₀ := (word_eq.mp hu).2 0 (by simp)
    exact (sign_center ternary ⟨G.tile n, a⟩).symm.trans
      ((iff_of_eq (congrArg (fun c => c = true) h₀)).trans (sign_center ternary ⟨G.tile m, b⟩))
  refine ⟨t.finite_rule n m ?_, hs _ _ (aligned_words hu he), ?_⟩
  · unfold occurs
    rw [t.direction, t.direction]
    exact aligned_words (word_shrink h (le_max_right _ _)) he
  · change decide (ternary (G.tile n) = a) = decide (ternary (G.tile m) = b)
    by_cases h' : ternary (G.tile n) = a
    · rw [decide_eq_true h', decide_eq_true (he.mp h')]
    · rw [decide_eq_false h', decide_eq_false (mt he.mpr h')]

theorem compatible (t : Tiling G P r R) (fill : ℤ → Letter) (hf : ByWindow fill)
    (live : ∀ j : L.ParentId, (Change.mk L.parentOf fill).Live (L.centre (j, false))) :
    (Change.mk L.parentOf fill).Compatible G L.Q L.s := by
  refine ⟨L.cuts, L.groups t, change_rule t _ hf, ?_⟩
  intro a ha
  let j : L.ParentId := ⟨a, ha⟩
  have hp : L.parentOf (L.centre (j, false)) = a := L.parentOf_centre (j, false)
  refine ⟨L.centre (j, false), L.distinguished t _, hp, ?_, live j⟩
  change ternary (L.centre (j, false)) = ternary (L.parentOf (L.centre (j, false)))
  rw [hp]
  exact L.aligned (j, false)

/-! ## Reading the selected children from an oriented window -/

private theorem slide_back (x i : ℤ) (b : Bool) :
    (⟨(⟨x, b⟩ : Occ).atOffset i, b⟩ : Occ).slide (-i) = ⟨x, b⟩ := by
  cases b <;> simp [Occ.slide, Occ.atOffset]

private theorem slide_forth (x i : ℤ) (b : Bool) :
    ((⟨x, b⟩ : Occ).slide (-i)).atOffset i = x := by
  cases b <;> simp [Occ.slide, Occ.atOffset]

theorem offset_le (i : L.Index) : (L.offset i).natAbs ≤ (L.radius i.1).natAbs := by
  have h := L.centre_inside i
  simp only [Contains, start, stop, centre, occ, Occ.atOffset] at h
  cases he : ternary i.1.val <;> simp [he] at h <;> omega

theorem back_to_parent (i : L.Index) :
    (⟨L.centre i, ternary (L.centre i)⟩ : Occ).slide (-(L.offset i)) = L.occ i.1 := by
  rw [L.aligned]
  exact slide_back i.1.val (L.offset i) (ternary i.1.val)

/-- The oriented window at a selected child determines both its index bit
and any prescribed finite window at its parent. This applies even when
the comparison site m is not known a priori to be a midpoint. -/
theorem selected_windows (n : ℕ) :
    ∃ w : ℕ, ∀ (i : L.Index) (m : ℤ),
      word ternary w ⟨L.centre i, ternary (L.centre i)⟩ = word ternary w ⟨m, ternary m⟩ →
      ∃ j : L.ParentId, L.centre (j, i.2) = m ∧
        word ternary n (L.occ i.1) = word ternary n (L.occ j) := by
  obtain ⟨k, hk⟩ := L.cuts.frequent.radius_bound
  let u := L.s + k + L.n + n
  refine ⟨k + u, ?_⟩
  intro i m h
  have hd : (L.radius i.1).natAbs ≤ k := hk i.1.val _ (L.next i.1)
  have ho := (L.offset_le i).trans hd
  let p := (⟨m, ternary m⟩ : Occ).slide (-(L.offset i))
  have hw : word ternary u (L.occ i.1) = word ternary u p := by
    rw [← L.back_to_parent i]
    exact word_slide h (by omega)
  have hs : Same ternary (L.s + k) i.1.val p.site :=
    word_same (word_shrink hw (s := L.s + k) (by dsimp [u]; omega))
  have hn := L.cuts.rule.transfer_tile hs (L.next i.1) hd
  let j : L.ParentId := ⟨p.site, L.radius i.1, hn⟩
  have hp : ternary p.site = p.pos := by
    apply (sign_center ternary p).mp
    rw [← (word_eq.mp hw).2 0 (by simp)]
    exact (sign_center ternary (L.occ i.1)).mpr rfl
  have hj : L.occ j = p := by
    change (⟨p.site, ternary p.site⟩ : Occ) = p
    rw [hp]
  rw [← hj] at hw
  have he : L.plan i.1 = L.plan j :=
    congrArg L.table (word_shrink hw (s := L.n) (by dsimp [u]; omega))
  have hi : L.offset (j, i.2) = L.offset i := by
    simp only [offset, he]
  refine ⟨j, ?_, word_shrink hw (by dsimp [u]; omega)⟩
  change (L.occ j).atOffset (L.offset (j, i.2)) = m
  rw [hi, hj]
  exact slide_forth m (L.offset i) (ternary m)

/-- Each child can have a different letter, depending only on a finite
window at the signed parent. -/
def ByParent (s : L.Index → α) : Prop :=
  ∃ n : ℕ, ∀ j j' : L.ParentId,
    word ternary n (L.occ j) = word ternary n (L.occ j') →
      ∀ b : Bool, s (j, b) = s (j', b)

def writeLetters (base : ℤ → Letter) (s : L.Index → Letter) : ℤ → Letter := by
  classical
  exact fun m => if h : ∃ i, L.centre i = m then s h.choose else base m

theorem writeLetters_on (base : ℤ → Letter) (s : L.Index → Letter) (i : L.Index) :
    L.writeLetters base s (L.centre i) = s i := by
  classical
  have h : ∃ j, L.centre j = L.centre i := ⟨i, rfl⟩
  simp only [writeLetters, dite_eq_left h]
  exact congrArg s (L.centre_injective h.choose_spec)

theorem writeLetters_off (base : ℤ → Letter) (s : L.Index → Letter) (m : ℤ)
    (hm : ¬ ∃ i, L.centre i = m) : L.writeLetters base s m = base m := by
  classical
  simp only [writeLetters, dite_eq_right hm]

theorem writeLetters_local {base : ℤ → Letter} {s : L.Index → Letter}
    (hb : ByWindow base) (hs : L.ByParent s) : ByWindow (L.writeLetters base s) := by
  obtain ⟨n, hn⟩ := hs
  obtain ⟨w, hw⟩ := L.selected_windows n
  obtain ⟨k, hk⟩ := hb
  refine ⟨max w k, ?_⟩
  intro m m' he
  by_cases h : ∃ i, L.centre i = m
  · obtain ⟨i, rfl⟩ := h
    obtain ⟨j, hj, he'⟩ := hw i m' (word_shrink he (le_max_left _ _))
    rw [← hj, L.writeLetters_on, L.writeLetters_on]
    exact hn i.1 j he' i.2
  · have h' : ¬ ∃ i, L.centre i = m' := by
      rintro ⟨i, rfl⟩
      obtain ⟨j, hj, _⟩ := hw i m (word_shrink he.symm (le_max_left _ _))
      exact h ⟨(j, i.2), hj⟩
    rw [L.writeLetters_off _ _ _ h, L.writeLetters_off _ _ _ h']
    exact hk m m' (word_shrink he (le_max_right _ _))

/-- One live address on the U child preserves the mark in every new tile.
The V letter and all unchanged baseline letters need only be local. -/
theorem writeLetters_compatible (t : Tiling G P r R) {base : ℤ → Letter} {s : L.Index → Letter}
    (hb : ByWindow base) (hs : L.ByParent s)
    (live : ∀ j : L.ParentId, ∃ u v, ∀ q x,
      (s (j, false)).F q false (Sep.front u x) = Sep.front v (q false x)) :
    (Change.mk L.parentOf (L.writeLetters base s)).Compatible G L.Q L.s := by
  apply L.compatible t _ (L.writeLetters_local hb hs)
  intro j
  unfold Change.Live
  simp only [L.writeLetters_on]
  exact live j

#print axioms parentOf_centre
#print axioms compatible
#print axioms selected_windows
#print axioms writeLetters_local
#print axioms writeLetters_compatible
end
end K2179.Spacing.Selection
