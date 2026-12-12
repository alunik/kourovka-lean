import K2179.Types
import K2179.Patch
import K2179.Station
import K2179.Expand

/-!
# One fixed binary entry for an oriented cut

A colour determines the cut coordinates and ownership. The correction in
the representative chart descends to a finite prefix substitution and the
same substitution acts in every occurrence, including the reflected ones.
-/

namespace K2179.Spacing.Selection.Types

open K2179.Charts (dyad)
open K2179.DyadicPL
open K2179.Localized (chart Site)
open K2179.Stages (Supply)
open K2179.Units (Parameter)
open K2179.Insert (X)
open K2179.Letters (Letter)
open scoped Classical

noncomputable section

variable {P : ℤ → Prop} {D z : ℝ} {k : ℕ} {L : Selection P D} {J : Line}
variable (T : L.Types k z)

def cutCenter (c : T.Color) (b : Bool) : ℝ := if b then T.width c else 0

def cutChart (c : T.Color) (b : Bool) : Line :=
  Corrections.join 0 1 (T.cutCenter c b - 3*D) (T.cutCenter c b + 3*D)

theorem cutChart_spec (hD : D ∈ dyad) (c : T.Color) (b : Bool) :
    Chart (T.cutChart c b) 0 1 ((if b then T.width c else 0) - 3*D)
      ((if b then T.width c else 0) + 3*D) := by
  have ha : T.cutCenter c b ∈ dyad := by
    unfold cutCenter
    split
    · exact T.width_dyadic c
    · exact dyad.zero_mem
  have h₃ : 3*D ∈ dyad := dyad.mul_mem (by simp) hD
  obtain ⟨h,h₀,h₁⟩ := Corrections.join_spec dyad.zero_mem dyad.one_mem
    (dyad.sub_mem ha h₃) (dyad.add_mem ha h₃) zero_lt_one (by linarith [L.pos])
  exact ⟨twoPieces h 0 1,h₀,h₁⟩

theorem cut_distance {c : T.Color} {j : L.ParentId} (hj : T.color j = c)
    (b : Bool) (t : ℝ) :
    |chart (L.anchor j) t - L.cut (L.face j b)| = |t - T.cutCenter c b| := by
  rw [← L.chart_face, cutCenter, T.width_eq hj]
  unfold chart
  split <;> simp
  have e (a : ℝ) : |-t + a| = |t - a| := by
    rw [show -t + a = -(t - a) by ring, abs_neg]
  exact e _

theorem cut_range (hD : D ∈ dyad) (c : T.Color) (b : Bool) (x : X) :
    T.cutChart c b (Split.value x) ∈ Set.Icc (-(3*D)) (T.width c + 3*D) := by
  have h := (T.cutChart_spec hD c b).maps
    (show Split.value x ∈ Set.Icc (0 : ℝ) 1 from Split.value_bounds x)
  have hp := T.width_pos c
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
    constructor <;> linarith [h.1,h.2]

theorem cut_surjective (hD : D ∈ dyad) (c : T.Color) (b : Bool) {t : ℝ}
    (ht : |t - T.cutCenter c b| ≤ 3*D) : ∃ x, T.cutChart c b (Split.value x) = t := by
  have h := T.cutChart_spec hD c b
  have hi : t ∈ Set.Icc (T.cutCenter c b - 3*D) (T.cutCenter c b + 3*D) := by
    rw [abs_le] at ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨x,hx⟩ := Split.value_onto (h.symm.maps hi)
  exact ⟨x,by rw [hx,OrderIso.apply_symm_apply]⟩

theorem read_global (p : Site) (hJ : Global J) :
    Global (Corrections.read p.1 p.2 J) := by
  rcases p with ⟨n,b⟩
  cases b
  · exact Corrections.place_global (c := (n : ℝ)) (by simp) false hJ
  · have e : Corrections.read n true J = Corrections.place (-(n : ℝ)) true J := by
      apply OrderIso.ext
      funext x
      simp [Corrections.read_apply, Corrections.place_apply, Corrections.frame,
        Corrections.unframe, sub_eq_add_neg, add_comm]
    change Global (Corrections.read n true J)
    rw [e]
    exact Corrections.place_global (by simp) true hJ

/-- A global map which fixes the two endpoints may act arbitrarily outside
the chart. Its action on the chart is given by one Thompson map. -/
theorem fixed_entry {v : Line} {a b : ℝ} (hv : Chart v 0 1 a b) (hJ : Global J)
    (ha : J a = a) (hb : J b = b) :
    ∃ q : Supply, ∀ x : X, J (v (Split.value x)) = v (Split.value (q.val.val false x)) := by
  have hc : Chart J a b a b := ⟨hJ a b,ha,hb⟩
  have h := (hv.symm.comp hc).comp hv
  obtain ⟨g,hg,sg,eq⟩ := h.pl.fragment dyad.zero_mem dyad.one_mem zero_le_one h.left h.right
  obtain ⟨p,hp,ep⟩ := unit_realization (hg 0 1) sg
  let z : Parameter := ⟨Frozen.thompsonPair hp, Frozen.thompson_valid hp⟩
  let q : Supply := ⟨z,Frozen.finite_pieces (Perfect.good hp).pieces⟩
  refine ⟨q,fun x => ?_⟩
  have he : v.symm (J (v (Split.value x))) = Split.value (p.val x) := by
    calc
      _ = g (Split.value x) := (eq (Split.value_bounds x)).symm
      _ = _ := by rw [← ep, Split.toLine_value]
  have he' := congrArg v he
  rw [v.apply_symm_apply] at he'
  exact he'

theorem fixed_read (q : Supply) :
    ∃ w : List Letter, ∀ f : Parameter,
      Sep.Reads (Letters.run w f.property) [] [] (q.val.val false) := by
  refine ⟨[Frozen.constant q.val.property q.property.1 q.property.2], ?_⟩
  intro f x
  rw [Letters.run, List.map_singleton, List.prod_singleton]
  rfl

theorem away_endpoints
    (off : ∀ x : ℝ, (∀ i : L.Cut, 3*D ≤ |x - L.cut i|) → J x = x) :
    ∀ i : L.Cut, ∀ x : ℝ, |x - L.cut i| = 3*D → J x = x := by
  intro i x hx
  apply off
  intro j
  rcases lt_trichotomy i.val j.val with h|h|h
  · linarith [L.cut_gap i j h, le_abs_self (x - L.cut i), neg_le_abs (x - L.cut j)]
  · have he : i = j := Subtype.ext h
    rw [← he, hx]
  · linarith [L.cut_gap j i h, neg_le_abs (x - L.cut i), le_abs_self (x - L.cut j)]

/-- The same binary action in every occurrence of a given color. -/
def CutModel (J : Line) (c : T.Color) (b : Bool) (q : Supply) : Prop :=
  ∀ j, T.color j = c → ∀ x : X,
    (if L.owns j b then J (chart (L.anchor j) (T.cutChart c b (Split.value x)))
     else chart (L.anchor j) (T.cutChart c b (Split.value x))) =
    chart (L.anchor j) (T.cutChart c b (Split.value (q.val.val false x)))

theorem representative_entry (hD : D ∈ dyad) (hJ : Global J)
    (fix : ∀ i : L.Cut, ∀ x : ℝ, |x - L.cut i| = 3*D → J x = x)
    (c : T.Color) (b : Bool) :
    ∃ q : Supply, ∀ x : X,
      J (chart (L.anchor (T.rep c)) (T.cutChart c b (Split.value x))) =
      chart (L.anchor (T.rep c)) (T.cutChart c b (Split.value (q.val.val false x))) := by
  let p := L.anchor (T.rep c)
  let g := Corrections.read p.1 p.2 J
  have hg : Global g := read_global p hJ
  have hf (t : ℝ) (ht : |t - T.cutCenter c b| = 3*D) : g t = t := by
    apply Localized.chart_injective p
    have he : |chart p t - L.cut (L.face (T.rep c) b)| = 3*D :=
      (T.cut_distance (T.color_rep c) b t).trans ht
    exact (Corrections.frame_read p.1 p.2 J t).trans (fix _ _ he)
  have hd : 0 < 3*D := by linarith [L.pos]
  have hl : g (T.cutCenter c b - 3*D) = T.cutCenter c b - 3*D :=
    hf _ (by rw [show T.cutCenter c b - 3*D - T.cutCenter c b = -(3*D) by ring,
      abs_neg, abs_of_pos hd])
  have hr : g (T.cutCenter c b + 3*D) = T.cutCenter c b + 3*D :=
    hf _ (by rw [add_sub_cancel_left, abs_of_pos hd])
  obtain ⟨q,hq⟩ := fixed_entry (T.cutChart_spec hD c b) hg hl hr
  refine ⟨q,fun x => ?_⟩
  exact (Corrections.frame_read p.1 p.2 J _).symm.trans (congrArg (chart p) (hq x))

theorem cut_entry_endpoints (hD : D ∈ dyad) (hJ : Global J)
    (fix : ∀ i : L.Cut, ∀ x : ℝ, |x - L.cut i| = 3*D → J x = x)
    (forward : ∀ {i j : L.ParentId}, T.color i = T.color j →
      ∀ x ∈ Set.Icc (-(3*D)) ((L.radius i : ℝ) + 3*D),
        ∃ y, J (chart (L.anchor i) x) = chart (L.anchor i) y ∧
          J (chart (L.anchor j) x) = chart (L.anchor j) y)
    (c : T.Color) (b : Bool) :
    ∃ q : Supply, T.CutModel J c b q ∧
      ∃ w : List Letter, ∀ f : Parameter,
        Sep.Reads (Letters.run w f.property) [] [] (q.val.val false) := by
  by_cases owns : L.owns (T.rep c) b
  · obtain ⟨q,hq⟩ := T.representative_entry hD hJ fix c b
    refine ⟨q,?_,fixed_read q⟩
    intro j hj x
    have e := (T.color_rep c).trans hj.symm
    rw [ite_eq_left ((T.owns_iff e b).mp owns)]
    obtain ⟨y,hy,hy'⟩ := forward e _ (T.cut_range hD c b x)
    have he := Localized.chart_injective _ (hy.symm.trans (hq x))
    rw [hy', he]
  · let q := Stages.baseline Units.empty Rotations.F.one_mem
    refine ⟨q,?_,fixed_read q⟩
    intro j hj x
    have e := (T.color_rep c).trans hj.symm
    rw [ite_eq_right (fun h => owns ((T.owns_iff e b).mpr h))]
    rfl

theorem cut_entry (hD : D ∈ dyad) (hJ : Global J)
    (off : ∀ x : ℝ, (∀ i : L.Cut, 3*D ≤ |x - L.cut i|) → J x = x)
    (forward : ∀ {i j : L.ParentId}, T.color i = T.color j →
      ∀ x ∈ Set.Icc (-(3*D)) ((L.radius i : ℝ) + 3*D),
        ∃ y, J (chart (L.anchor i) x) = chart (L.anchor i) y ∧
          J (chart (L.anchor j) x) = chart (L.anchor j) y)
    (c : T.Color) (b : Bool) :
    ∃ q : Supply, T.CutModel J c b q ∧
      ∃ w : List Letter, ∀ f : Parameter,
        Sep.Reads (Letters.run w f.property) [] [] (q.val.val false) :=
  T.cut_entry_endpoints hD hJ (away_endpoints off) forward c b

#print axioms cutChart_spec
#print axioms fixed_entry
#print axioms fixed_read
#print axioms cut_entry_endpoints
#print axioms cut_entry

end
end K2179.Spacing.Selection.Types

namespace K2179.Patch

open K2179.Stages (Grid Alphabet Supply)
open K2179.Units (Parameter)
open K2179.Letters (Letter)

theorem Spec.cut_entry {A : Alphabet} {G : Grid} {g : K2179.Word A.d}
    {p : A.Prepared G g} {L : Spacing.Selection p.P (p.D : ℝ)}
    {k N : ℕ} {z : ℝ} {T : L.Types k z} {J : Line}
    (h : Spec p L T N J) (c : T.Color) (b : Bool) :
    ∃ q : Supply, T.CutModel J c b q ∧
      ∃ w : List Letter, ∀ f : Parameter,
        Sep.Reads (Letters.run w f.property) [] [] (q.val.val false) :=
  T.cut_entry (by simp) h.global h.off h.forward c b

#print axioms Spec.cut_entry

end K2179.Patch
