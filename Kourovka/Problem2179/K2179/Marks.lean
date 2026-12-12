import K2179.Types
import K2179.Access

/-!
# Marked prefix charts in the coordinates of a parent

An old distinguished unit has an odd doubled centre. Record its signed
offset from the parent midpoint. In every matching parent the same offset
gives a unit in the same indexed child and its letter is unchanged. The
guarded unit interval is strictly inside the parent, as are both of the
prefix charts obtained from the mark.
-/

namespace K2179.Spacing.Selection

open K2179.Recurrence K2179.Selectors K2179.Stages K2179.Units
open K2179.Localized (chart)
open K2179.Access (Inside address address_value)
open K2179.Split (value value_mirror)
open K2179.Insert (X)

noncomputable section

variable {P : ℤ → Prop} {D z : ℝ} {G : Grid} {r R k : ℕ}
variable (L : Selection P D)

private theorem between_child (j : L.ParentId) (b : Bool) (i : ℤ) :
    (L.lo (j,b) < (L.occ j).atOffset i ∧ (L.occ j).atOffset i < L.hi (j,b)) ↔
    (L.offset (j,b) - L.width (j,b) < i ∧ i < L.offset (j,b) + L.width (j,b)) := by
  cases h : ternary j.val <;> simp [lo, hi, centre, occ, Occ.atOffset, h] <;> omega

private theorem inside_parent (j : L.ParentId) (i : ℤ) :
    (L.start j + 1 < (L.occ j).atOffset i ∧ (L.occ j).atOffset i + 1 < L.stop j) ↔
    (1 - L.radius j < i ∧ i + 1 < L.radius j) := by
  cases h : ternary j.val <;> simp [start, stop, occ, Occ.atOffset, h] <;> omega

private theorem offset_unit (t : Tiling G P r R) {j : L.ParentId} {b : Bool} {n : ℤ}
    (hn : G.tile n = L.centre (j,b)) :
    ∃ i : ℤ, (L.occ j).atOffset i = 2*n+1 ∧ 1 - L.radius j < i ∧ i+1 < L.radius j := by
  let i := if ternary j.val then 2*n+1-j.val else j.val-(2*n+1)
  have e : (L.occ j).atOffset i = 2*n+1 := by
    cases h : ternary j.val <;> simp [i, occ, Occ.atOffset, h]
  refine ⟨i, e, (L.inside_parent j i).mp ?_⟩
  rw [e]
  obtain ⟨hl, hr⟩ := L.unit_bounds t (j,b) n hn
  have h : L.start j + L.guard < L.lo (j,b) ∧ L.hi (j,b) + L.guard < L.stop j :=
    L.margins (j,b)
  have hg := L.guard_pos
  omega

private theorem offset_tile (t : Tiling G P r R) {j j' : L.ParentId} {b : Bool} {n m i : ℤ}
    (hn : G.tile n = L.centre (j,b)) (hp : L.plan j = L.plan j')
    (hi : (L.occ j).atOffset i = 2*n+1) (hm : (L.occ j').atOffset i = 2*m+1) :
    G.tile m = L.centre (j',b) := by
  obtain ⟨hl, hr⟩ := L.unit_bounds t (j,b) n hn
  have h := (L.between_child j b i).mp (by rw [hi]; omega)
  have h' : L.lo (j',b) < 2*m+1 ∧ 2*m+1 < L.hi (j',b) := by
    rw [← hm, L.between_child]
    simpa only [offset, width, hp] using h
  obtain ⟨d, hd, h₁, h₂⟩ := t.centres m
  rcases next_cases hd (L.old (j',b)) with he | he | he
  · omega
  · omega
  · unfold lo Selection.hi at he
    omega

private theorem unit_occ (t : Tiling G P r R) {j : L.ParentId} {b : Bool} {n i : ℤ}
    (hn : G.tile n = L.centre (j,b)) (hi : (L.occ j).atOffset i = 2*n+1) :
    (L.occ j).slide i = occurs G n := by
  change Occ.mk ((L.occ j).atOffset i) (ternary j.val) = Occ.mk (2*n+1) (G.pos n)
  rw [hi, t.direction, hn, L.aligned]

/-- The same relative unit in another parent carries the same old letter. -/
private theorem matched_unit (t : Tiling G P r R) {j j' : L.ParentId} {b : Bool} {n i : ℤ}
    (hn : G.tile n = L.centre (j,b)) (hi : (L.occ j).atOffset i = 2*n+1)
    (hp : L.plan j = L.plan j') (hw : word ternary k (L.occ j) = word ternary k (L.occ j'))
    (hk : i.natAbs + R ≤ k) :
    ∃ m : ℤ, (L.occ j').atOffset i = 2*m+1 ∧ G.tile m = L.centre (j',b) ∧
      G.letter n = G.letter m := by
  have h := word_slide hw hk
  have parity := (word_eq.mp h).1
  change (L.occ j).atOffset i % 2 = (L.occ j').atOffset i % 2 at parity
  let m := ((L.occ j').atOffset i - 1) / 2
  have hm : (L.occ j').atOffset i = 2*m+1 := by unfold m; omega
  have ht := L.offset_tile t hn hp hi hm
  rw [L.unit_occ t hn hi, L.unit_occ t ht hm] at h
  exact ⟨m, hm, ht, t.finite_rule n m h⟩

/-- A unit with signed centre offset i in a tile of doubled radius d.
The local origin is the parent endpoint in its own orientation. -/
private def unitShift (d i : ℤ) : Line := Stretch.affine 0 (coord (d+i-1))

private theorem shift_value (d i : ℤ) (x : ℝ) :
    unitShift d i x = x + ((d : ℝ) + i - 1) / 2 := by
  change (2 : ℝ) ^ (0 : ℤ) * x + coord (d+i-1) = _
  simp [coord]

private theorem shift_inside {d i : ℤ} (hl : 1 - d < i) (hr : i+1 < d) :
    Inside 0 (d : ℝ) (unitShift d i) := by
  have h₁ : 1 - (d : ℝ) < (i : ℝ) := by exact_mod_cast hl
  have h₂ : (i : ℝ) + 1 < (d : ℝ) := by exact_mod_cast hr
  refine ⟨Stretch.affine_global 0 (coord_dyadic _) _ _, ?_, ?_⟩
  · rw [shift_value]
    linarith
  · rw [shift_value]
    linarith

private theorem prefix_unit {j : L.ParentId} {i m : ℤ}
    (hi : (L.occ j).atOffset i = 2*m+1) (u : Sep.Word) (x : X) :
    chart (L.anchor j) ((unitShift (L.radius j) i * address u) (value x)) =
      cell m (ternary j.val) (Sep.front u x) := by
  change chart _ (unitShift _ _ (address u (value x))) = _
  rw [L.chart_anchor, shift_value, address_value, Bridge.front_eq]
  cases h : ternary j.val
  · have he : (j.val : ℝ) - i = 2 * (m : ℝ) + 1 := by
      exact_mod_cast (show j.val - i = 2*m+1 by simpa [occ, Occ.atOffset, h] using hi)
    simp [frame, cell, h, value_mirror]
    linarith
  · have he : (j.val : ℝ) + i = 2 * (m : ℝ) + 1 := by
      exact_mod_cast (show j.val + i = 2*m+1 by simpa [occ, Occ.atOffset, h] using hi)
    simp [frame, cell, h]
    linarith

/-- The fixed prefix pair works uniformly in the parent type and in
the assignment of parameters to all old tiles. -/
theorem mark_charts (t : Tiling G P r R) (hk : L.n ≤ k)
    (reach : ∀ j, (L.radius j).natAbs + R + L.s ≤ k) (j : L.ParentId) (b : Bool) :
    ∃ u v : Line, Inside 0 (L.radius j : ℝ) u ∧ Inside 0 (L.radius j : ℝ) v ∧
      ∀ j' : L.ParentId, word ternary k (L.occ j) = word ternary k (L.occ j') →
      ∀ (q : Values) (x : X), G.extra q (chart (L.anchor j') (u (value x))) =
        chart (L.anchor j') (v (value ((q (L.centre (j',b))).val false x))) := by
  obtain ⟨n, a, c, hn, _, _, he⟩ := L.distinguished t (j,b)
  obtain ⟨i, hi, hl, hr⟩ := L.offset_unit t hn
  have hu := shift_inside hl hr
  refine ⟨unitShift (L.radius j) i * address a, unitShift (L.radius j) i * address c,
    hu.sub a, hu.sub c, ?_⟩
  intro j' hw q x
  have hit := reach j
  have hp : L.plan j = L.plan j' := congrArg L.table (word_shrink hw hk)
  have hs := word_same (word_shrink hw (s := L.s + (L.radius j).natAbs) (by omega))
  have hd : L.radius j = L.radius j' :=
    radius_unique (L.cuts.rule.transfer_tile hs (L.parent j).2 le_rfl) (L.parent j').2
  obtain ⟨m, hm, ht, hf⟩ := L.matched_unit t hn hi hp hw (by omega)
  have ep : ternary j'.val = G.pos m := by rw [t.direction, ht, L.aligned]
  rw [hd, L.prefix_unit hm, L.prefix_unit hm, ep, G.act, ← hf, ht, he]

/-- An explicit eventual statement with the dyadic charts and all four
strict inequalities displayed. -/
theorem eventual_mark_charts (t : Tiling G P r R) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ (j : L.ParentId) (b : Bool),
    ∃ u v : Line,
      DyadicPL.Chart u 0 1 (u 0) (u 1) ∧ 0 < u 0 ∧ u 1 < (L.radius j : ℝ) ∧
      DyadicPL.Chart v 0 1 (v 0) (v 1) ∧ 0 < v 0 ∧ v 1 < (L.radius j : ℝ) ∧
      ∀ j' : L.ParentId, word ternary k (L.occ j) = word ternary k (L.occ j') →
      ∀ (q : Values) (x : X), G.extra q (chart (L.anchor j') (u (value x))) =
        chart (L.anchor j') (v (value ((q (L.centre (j',b))).val false x))) := by
  obtain ⟨B, hB⟩ := L.cuts.frequent.radius_bound
  refine ⟨L.n + B + R + L.s, ?_⟩
  intro k hk j b
  have reach (i : L.ParentId) : (L.radius i).natAbs + R + L.s ≤ k := by
    have h := hB i.val (L.radius i) (L.parent i).2
    omega
  obtain ⟨u,v,hu,hv,he⟩ := L.mark_charts t (by omega) reach j b
  exact ⟨u, v, hu.chart, hu.left, hu.right, hv.chart, hv.left, hv.right, he⟩

namespace Types

variable {L} (T : L.Types k z)

/-- In particular one pair of charts suffices throughout a colour class. -/
theorem mark_charts (t : Tiling G P r R) (hk : R ≤ k) (c : T.Color) (b : Bool) :
    ∃ u v : Line, Inside 0 (T.width c) u ∧ Inside 0 (T.width c) v ∧
      ∀ j : L.ParentId, T.color j = c →
      ∀ (q : Values) (x : X), G.extra q (chart (L.anchor j) (u (value x))) =
        chart (L.anchor j) (v (value ((q (L.centre (j,b))).val false x))) := by
  have reach (i : L.ParentId) : (L.radius i).natAbs + R + L.s ≤ T.r := by
    have h := T.reach i
    omega
  obtain ⟨u,v,hu,hv,h⟩ := L.mark_charts t T.controls reach (T.rep c) b
  exact ⟨u,v,hu,hv, fun j hj => h j (T.word_eq ((T.color_rep c).trans hj.symm))⟩

end Types

#print axioms mark_charts
#print axioms eventual_mark_charts
#print axioms Types.mark_charts

end
end K2179.Spacing.Selection
