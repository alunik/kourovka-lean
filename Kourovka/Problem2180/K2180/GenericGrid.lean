import K2180.GenericStops
import K2180.GenericMatch

/-! Signed coordinates of a site. The correction height is unchanged by
these arrows because they belong to the original countable list of
constant charts. -/

noncomputable section
namespace K2180.Generic
open Set History Ports Fibers Local
open K2179.Localized (Site chart)
open K2179.Recurrence K2179.LocalRules K2179.Selectors

def opposite (t : Site) : Site := (if t.2 then -t.1 else t.1,t.2)
def grid (t u : Site) := (pose u).comp (pose (opposite t))
def grids (p : Site × Site) := openChart (grid p.1 p.2)

lemma opposite_chart (t : Site) (z : ℝ) : chart (opposite t) (chart t z) = z := by
  cases e : t.2 <;> simp [chart,opposite,e]

lemma chart_opposite (t : Site) (z : ℝ) : chart t (chart (opposite t) z) = z := by
  cases e : t.2 <;> simp [chart,opposite,e]

lemma grid_chart (t u : Site) (z : ℝ) : grid t u (chart t z) = chart u z :=
  congrArg (chart u) (opposite_chart t z)

lemma grid_cancel (t u : Site) (z : ℝ) : grid u t (grid t u z) = z := by
  change grid u t (chart u (chart (opposite t) z)) = _
  rw [grid_chart,chart_opposite]

lemma grid_maps (L : Cover) (t u : Site) : L.maps (grid t u) (grid t u) := by
  have e := L.comp (pose_map L u) (pose_map L (opposite t))
  exact e

lemma grid_shift {t u : Site} (hs : t.2 = u.2) (y : ℝ) :
    grid t u y = y + (((2*u.1 : ℤ) : ℝ) - ((2*t.1 : ℤ) : ℝ)) / 2 := by
  change chart u (chart (opposite t) y) = _
  cases e : u.2 <;> simp [opposite,chart,hs,e] <;> ring

lemma grid_flip {t u : Site} (hs : t.2 ≠ u.2) (y : ℝ) :
    grid t u y = (((2*u.1 : ℤ) : ℝ) + ((2*t.1 : ℤ) : ℝ)) / 2 - y := by
  change chart u (chart (opposite t) y) = _
  cases e : t.2 <;> cases e' : u.2 <;> simp [e,e'] at hs <;>
    simp [opposite,chart,e,e'] <;> ring

lemma grid_dist (t u : Site) (y : ℝ) :
    |grid t u y - center u| = |y - center t| := by
  by_cases h : t.2 = u.2
  · rw [grid_shift h]
    congr 1
    unfold center
    push_cast
    ring
  · rw [grid_flip h,← abs_neg (y - center t)]
    congr 1
    unfold center
    push_cast
    ring

lemma same_straight {t u : Site} {r : ℕ} (e : label r t = label r u) (h : t.2 = u.2) :
    Straight ternary r (2*t.1) (2*u.1) := by
  obtain ⟨hp,he⟩ := word_eq.mp e
  refine ⟨hp,?_⟩
  intro i hi
  cases e' : u.2
  · simpa [sign,doubled,h,e'] using he (-i) (by simpa using hi)
  · simpa [sign,doubled,h,e'] using he i hi

lemma same_reversed {t u : Site} {r : ℕ} (e : label r t = label r u) (h : t.2 ≠ u.2) :
    Reversed ternary r (2*t.1) (2*u.1) := by
  obtain ⟨hp,he⟩ := word_eq.mp e
  refine ⟨hp,?_⟩
  intro i hi
  cases e' : t.2 <;> cases e'' : u.2 <;> simp [e',e''] at h
  · simpa [sign,doubled,e',e'',sub_eq_add_neg] using
      congrArg Bool.not (he (-i) (by simpa using hi))
  · simpa [sign,doubled,e',e''] using he i hi

theorem grid_rule {t u : Site} {r : ℕ} {M y : ℝ} {g : Line}
    (h : K2179.Baseline.RuleAt ternary g M r) (e : label r t = label r u)
    (hy : |y - center t| ≤ M) : grid t u (g y) = g (grid t u y) := by
  obtain ⟨ht,hf⟩ := h (2*t.1) (2*u.1) y (by simpa [center] using hy)
  by_cases he : t.2 = u.2
  · rw [grid_shift he,grid_shift he]
    exact (ht (same_straight e he)).symm
  · rw [grid_flip he,grid_flip he]
    exact (hf (same_reversed e he)).symm

end K2180.Generic
