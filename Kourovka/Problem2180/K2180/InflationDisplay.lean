import K2180.InflationColors
import K2180.InflationRegister

/-! Intrinsic cuts on the real line and countable displays of its
color data. A color is witnessed on an open neighborhood. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation
open Sheets Set Filter Topology

structure Display (f : ℝ ≃o ℝ) where
  X : Type
  lin : LinearOrder X
  ct : Countable X
  chart : Chart X
  F : X ≃o X
  pattern : Pattern F
  commute : ∀ z, f (chart.e z) = chart.e (F z)

attribute [instance] Display.lin Display.ct

def Shade (f : ℝ ≃o ℝ) (x : ℝ) (c : Ordering) : Prop :=
  ∀ᶠ y in 𝓝 x, cmp (f y) y = c

structure Admissible (f : ℝ ≃o ℝ) (x : ℝ) : Prop where
  fixed : f x = x
  left : ∀ y < x, ∀ c, ∃ t ∈ Ioo y x, Shade f t c
  right : ∀ y > x, ∀ c, ∃ t ∈ Ioo x y, Shade f t c

namespace Display
variable {f : ℝ ≃o ℝ} (D : Display f)

theorem shade (z : D.X) : Shade f (D.chart.e z) (cmp (D.F z) z) := by
  rcases lt_trichotomy (D.F z) z with l|e|r
  · rw [(cmp_eq_lt_iff _ _).mpr l]
    have h : f (D.chart.e z) < D.chart.e z := by
      rw [D.commute]; exact D.chart.strict l
    have ho : IsOpen {t : ℝ | f t < t} := isOpen_lt f.continuous continuous_id
    exact Filter.mem_of_superset (ho.mem_nhds h) <| fun _ hx => (cmp_eq_lt_iff _ _).mpr hx
  · rw [(cmp_eq_eq_iff _ _).mpr e]
    obtain ⟨a,b,ha,hb,he⟩ := D.pattern.solid z e
    have k : EqOn f id (Ioo (D.chart.e a) (D.chart.e b)) := by
      apply D.chart.local_eq f.continuous continuous_id isOpen_Ioo
      intro t ht
      rw [D.commute,he t ⟨D.chart.strict.lt_iff_lt.mp ht.1,D.chart.strict.lt_iff_lt.mp ht.2⟩]
      rfl
    exact Filter.mem_of_superset (Ioo_mem_nhds (D.chart.strict ha) (D.chart.strict hb)) <|
      fun _ hx => (cmp_eq_eq_iff _ _).mpr (k hx)
  · rw [(cmp_eq_gt_iff _ _).mpr r]
    have h : D.chart.e z < f (D.chart.e z) := by
      rw [D.commute]; exact D.chart.strict r
    have ho : IsOpen {t : ℝ | t < f t} := isOpen_lt continuous_id f.continuous
    exact Filter.mem_of_superset (ho.mem_nhds h) <| fun _ hx => (cmp_eq_gt_iff _ _).mpr hx

theorem sample {a b t : ℝ} {c : Ordering} (ht : t ∈ Ioo a b) (h : Shade f t c) :
    ∃ x : D.X, D.chart.e x ∈ Ioo a b ∧ cmp (D.F x) x = c := by
  obtain ⟨U,hs,ho,hu⟩ := mem_nhds_iff.mp h
  obtain ⟨_,⟨hv,hx⟩,x,rfl⟩ := mem_closure_iff.1 (D.chart.hits.dense t) _
    (ho.inter isOpen_Ioo) ⟨hu,ht⟩
  have he : cmp (f (D.chart.e x)) (D.chart.e x) = c := hs hv
  rw [D.commute,cmp_mono D.chart.strict] at he
  exact ⟨x,hx,he⟩

end Display

theorem cut_of_sides {f : ℝ ≃o ℝ} {x : ℝ}
    (l : ∀ y < x, ∀ c, ∃ t ∈ Ioo y x, Shade f t c)
    (r : ∀ y > x, ∀ c, ∃ t ∈ Ioo x y, Shade f t c) : Admissible f x := by
  refine ⟨?_,l,r⟩
  rcases lt_trichotomy (f x) x with a|a|a
  · obtain ⟨t,⟨u,v⟩,k⟩ := l (f x) a .eq
    have h : f t = t := (cmp_eq_eq_iff _ _).mp (mem_of_mem_nhds k)
    have e := f.strictMono v
    rw [h] at e
    exact False.elim (u.asymm e)
  · exact a
  · obtain ⟨t,⟨u,v⟩,k⟩ := r (f x) a .eq
    have h : f t = t := (cmp_eq_eq_iff _ _).mp (mem_of_mem_nhds k)
    have e := f.strictMono u
    rw [h] at e
    exact False.elim (v.asymm e)

namespace Realization
variable {G : Subgroup Perm} {A : Cloud G} {C : Cocycle G}
variable (L : Realization A C) (s : SignedGroup G) (hC : C.Full)
variable (f : ℝ ≃o ℝ) (m : f.toEquiv ∈ G)

def display : Display (L.line f m) where
  X := A.Spot
  lin := inferInstance
  ct := inferInstance
  chart := L.chart
  F := A.inc C s (g := ⟨f.toEquiv,m⟩) f.strictMono
  pattern := A.pattern C s (g := ⟨f.toEquiv,m⟩) f.strictMono hC
  commute t := L.sample _ t

def coord (x : A.E) (b : Bool) (t : ℚ) := L.chart.e (A.pt x b t)
def seam (x : A.E) := sSup (range (L.coord x false))

theorem coord_strict (x : A.E) (b : Bool) : StrictMono (L.coord x b) :=
  L.chart.strict.comp (A.strict x b)

theorem at_seam (x : A.E) (t u : ℚ) :
    L.coord x false t < L.seam x ∧ L.seam x < L.coord x true u := by
  have bound (v : ℚ) : L.coord x true v ∈ upperBounds (range (L.coord x false)) := by
    rintro _ ⟨q,rfl⟩
    exact (L.chart.strict (A.lower x q v)).le
  obtain ⟨t',ht⟩ := exists_gt t
  obtain ⟨u',hu⟩ := exists_lt u
  exact ⟨(L.coord_strict x _ ht).trans_le (le_csSup ⟨_,bound u⟩ ⟨t',rfl⟩),
    (csSup_le (range_nonempty _) (bound u')).trans_lt (L.coord_strict x _ hu)⟩

theorem seam_val (x : A.E) : L.π (L.seam x) = x.val := by
  obtain ⟨a,b⟩ := L.at_seam x 0 0
  have l : L.π (L.coord x false 0) = x.val := L.down _
  have r : L.π (L.coord x true 0) = x.val := L.down _
  exact le_antisymm ((L.mono b.le).trans_eq r) (l.symm.trans_le (L.mono a.le))

theorem coord_left (x : A.E) {a : ℝ} (ha : a < L.seam x) :
    ∃ q, a < L.coord x false q := by
  by_contra! bad
  exact ha.not_ge (csSup_le (range_nonempty _) (by rintro _ ⟨q,rfl⟩; exact bad q))

theorem coord_right (x : A.E) {b : ℝ} (hb : L.seam x < b) :
    ∃ q, L.coord x true q < b := by
  obtain ⟨z,hz,kz⟩ := L.chart.hits _ _ hb
  obtain ⟨y,a,t,rfl⟩ := A.decom z
  have le : x.val ≤ y.val := by
    have k := L.mono hz.le
    rw [L.seam_val,L.down,A.down_pt] at k
    exact k
  rcases le.eq_or_lt with h | h
  · have e : x = y := Subtype.ext h
    subst y
    cases a
    · exact False.elim (hz.asymm (L.at_seam x t 0).1)
    · exact ⟨t,kz⟩
  exact ⟨0,(L.chart.strict (A.under h)).trans kz⟩

include s hC in
theorem admissible (x : A.E) (h : Boundary (⟨f.toEquiv,m⟩ : G) x.val) :
    Admissible (L.line f m) (L.seam x) := by
  have hv := A.half_sides C s (g := ⟨f.toEquiv,m⟩) f.strictMono hC h
  apply cut_of_sides
  · intro y hy c
    obtain ⟨t,ht⟩ := L.coord_left x hy
    obtain ⟨r,lr,hr⟩ := (hv false t c).2
    refine ⟨L.coord x false r,⟨ht.trans (L.coord_strict x _ lr),(L.at_seam x r 0).1⟩,?_⟩
    rw [← hr]
    exact (L.display s hC f m).shade (A.pt x false r)
  · intro y hy c
    obtain ⟨t,ht⟩ := L.coord_right x hy
    obtain ⟨r,lr,hr⟩ := (hv true t c).1
    refine ⟨L.coord x true r,⟨(L.at_seam x 0 r).2,(L.coord_strict x _ lr).trans ht⟩,?_⟩
    rw [← hr]
    exact (L.display s hC f m).shade (A.pt x true r)
end Realization

theorem guard_boundary {G : Subgroup Perm} (s : SignedGroup G) (A : Cloud G)
    {g : G} {a b : ℝ} (l : ∃ y ∈ Ioo a b, g.val y < y)
    (r : ∃ y ∈ Ioo a b, y < g.val y) :
    ∃ x : A.E, x.val ∈ Ioo a b ∧ Boundary g x.val := by
  obtain ⟨u,⟨lu,ru⟩,hu⟩ := l
  obtain ⟨v,⟨lv,rv⟩,hv⟩ := r
  have hu' : u ∈ Icc (min u v) (max u v) := ⟨min_le_left _ _,le_max_left _ _⟩
  have hv' : v ∈ Icc (min u v) (max u v) := ⟨min_le_right _ _,le_max_right _ _⟩
  have hc : Continuous (fun t => g.val t - t) := (Signed.cont (s g)).sub continuous_id
  obtain ⟨z,hz,ez⟩ := isPreconnected_Icc.intermediate_value hu' hv' hc.continuousOn
    (show (0:ℝ) ∈ Icc (g.val u-u) (g.val v-v) from ⟨by linarith,by linarith⟩)
  obtain ⟨x,⟨hx,hy⟩,bx⟩ := boundary_between s (g := g) ⟨z,hz,sub_eq_zero.mp ez⟩
    ⟨u,hu',hu.ne⟩
  obtain ⟨y,hy,ly,ry,by'⟩ := A.samples g ((lt_min lu lv).trans_le hx)
    (hy.trans_lt (max_lt ru rv)) bx
  exact ⟨⟨y,hy⟩,⟨ly,ry⟩,by'⟩

def Guards (L : Cover) (f g : ℝ ≃o ℝ) : Prop :=
  ∀ a b : ℝ, (∃ y ∈ Ioo a b, f y < y) → (∃ y ∈ Ioo a b, y < f y) →
    ∃ x, L.π x ∈ Ioo a b ∧ Admissible g x

theorem enrich (R : Register) :
    ∃ L : Cover, R.Lifted L ∧ ∀ f ∈ R.lines, ∃ g : ℝ ≃o ℝ,
      L.maps f g ∧ Nonempty (Display g) ∧ Guards L f g := by
  obtain ⟨G,hG,B⟩ := registry R
  letI := hG
  obtain ⟨A,_⟩ := Cloud.exists_cloud G ∅ countable_empty
  obtain ⟨L,N⟩ := Realization.normalized_exists A (colored B.signed) B.signed B.grid
  refine ⟨L.cover B.signed N,B.lifted L N,fun f hf => ?_⟩
  have m := B.contains f hf
  refine ⟨L.line f m,L.line_lift f m,⟨L.display B.signed (full B.signed) f m⟩,?_⟩
  intro a b l r
  obtain ⟨x,hx,bx⟩ := guard_boundary B.signed A (g := ⟨f.toEquiv,m⟩) (a := a) (b := b) l r
  refine ⟨L.seam x,?_,L.admissible B.signed (full B.signed) f m x bx⟩
  change L.π (L.seam x) ∈ Ioo a b
  rw [L.seam_val]; exact hx

#print axioms enrich
end K2180.Inflation
