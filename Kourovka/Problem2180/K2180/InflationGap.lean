import K2180.InflationClosed
import K2180.InflationDisplay
import K2180.Conjugacy
import K2180.TransportCuts

/-! On a gap bounded by two admissible cuts the interior samples
satisfy Vivid. Complete the conjugacy on those samples including
the two fixed endpoints. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation
open Set Function

variable {f g : ℝ ≃o ℝ} {a b c d : ℝ}

def clip (ha : Admissible f a) (hb : Admissible f b) : Icc a b ≃o Icc a b where
  toFun x := ⟨f x,by
    constructor
    · exact ha.fixed.symm.trans_le (f.monotone x.property.1)
    · exact (f.monotone x.property.2).trans_eq hb.fixed⟩
  invFun x := ⟨f.symm x,⟨f.le_symm_apply.mpr (ha.fixed.trans_le x.property.1),
    f.symm_apply_le.mpr (x.property.2.trans_eq hb.fixed.symm)⟩⟩
  left_inv x := Subtype.ext (f.symm_apply_apply _)
  right_inv x := Subtype.ext (f.apply_symm_apply _)
  map_rel_iff' := f.le_iff_le

namespace Display
variable (D : Display f)

def inner (a b : ℝ) : Set D.X := {x | D.chart.e x ∈ Ioo a b}

theorem icc {x y z : D.X} (hx : x ∈ D.inner a b) (hy : y ∈ D.inner a b)
    (hz : z ∈ Icc x y) : z ∈ D.inner a b :=
  ⟨hx.1.trans_le (D.chart.strict.monotone hz.1),
   (D.chart.strict.monotone hz.2).trans_lt hy.2⟩

instance inner_dense (a b : ℝ) : DenselyOrdered (D.inner a b) where
  dense x y h := by
    obtain ⟨z,l,r⟩ := D.chart.hits _ _ (D.chart.strict (show x.val < y.val from h))
    have u := D.chart.strict.lt_iff_lt.mp l
    have v := D.chart.strict.lt_iff_lt.mp r
    exact ⟨⟨z,D.icc x.property y.property ⟨u.le,v.le⟩⟩,u,v⟩

instance inner_top (a b : ℝ) : NoMaxOrder (D.inner a b) where
  exists_gt x := by
    obtain ⟨z,l,r⟩ := D.chart.hits _ _ x.property.2
    exact ⟨⟨z,x.property.1.trans l,r⟩,D.chart.strict.lt_iff_lt.mp l⟩

instance inner_bot (a b : ℝ) : NoMinOrder (D.inner a b) where
  exists_lt x := by
    obtain ⟨z,l,r⟩ := D.chart.hits _ _ x.property.1
    exact ⟨⟨z,l,r.trans x.property.2⟩,D.chart.strict.lt_iff_lt.mp r⟩

theorem inhabited (h : a < b) : Nonempty (D.inner a b) := by
  obtain ⟨z,l,r⟩ := D.chart.hits _ _ h
  exact ⟨⟨z,l,r⟩⟩

def mesh (h : a < b) : Mesh a b (D.inner a b) where
  ordered := h
  e z := ⟨D.chart.e z.val,Ioo_subset_Icc_self z.property⟩
  mono := fun x y h => D.chart.strict (show x.val < y.val from h)
  hits x y h := by
    obtain ⟨z,l,r⟩ := D.chart.hits _ _ (show x.val < y.val from h)
    exact ⟨⟨z,x.property.1.trans_lt l,r.trans_le y.property.2⟩,l,r⟩

variable (ha : Admissible f a) (hb : Admissible f b)

def restricted : D.inner a b ≃o D.inner a b where
  toFun x := ⟨D.F x.val,by
    change D.chart.e (D.F x.val) ∈ Ioo a b
    rw [← D.commute]
    exact ⟨ha.fixed.symm.trans_lt (f.strictMono x.property.1),
      (f.strictMono x.property.2).trans_eq hb.fixed⟩⟩
  invFun x := ⟨D.F.symm x.val,by
    constructor
    · apply f.lt_iff_lt.mp
      rw [ha.fixed,D.commute,OrderIso.apply_symm_apply]
      exact x.property.1
    · apply f.lt_iff_lt.mp
      rw [hb.fixed,D.commute,OrderIso.apply_symm_apply]
      exact x.property.2⟩
  left_inv x := Subtype.ext (D.F.symm_apply_apply _)
  right_inv x := Subtype.ext (D.F.apply_symm_apply _)
  map_rel_iff' := D.F.le_iff_le

theorem restricted_at (x : D.inner a b) :
    (D.restricted ha hb x).val = D.F x.val := rfl

theorem mesh_act (h : a < b) (x : D.inner a b) :
    clip ha hb ((D.mesh h).e x) = (D.mesh h).e (D.restricted ha hb x) :=
  Subtype.ext (D.commute x.val)

theorem restricted_color (x : D.inner a b) :
    cmp (D.restricted ha hb x) x = cmp (D.F x.val) x.val :=
  (cmp_mono (u := fun t : D.inner a b => t.val)
    (fun _ _ h => h) (D.restricted ha hb x) x).symm

theorem vivid : Vivid (D.restricted ha hb) := by
  constructor
  · intro x c
    obtain ⟨t,ht,st⟩ := ha.right _ x.property.1 c
    obtain ⟨u,hu,su⟩ := hb.left _ x.property.2 c
    obtain ⟨p,⟨l,r⟩,cp⟩ := D.sample ht st
    obtain ⟨q,⟨v,w⟩,cq⟩ := D.sample hu su
    let z : D.inner a b := ⟨p,l,r.trans x.property.2⟩
    let y : D.inner a b := ⟨q,x.property.1.trans v,w⟩
    exact ⟨⟨z,D.chart.strict.lt_iff_lt.mp r,(D.restricted_color ha hb z).trans cp⟩,
      ⟨y,D.chart.strict.lt_iff_lt.mp v,(D.restricted_color ha hb y).trans cq⟩⟩
  · intro x y h w c
    obtain ⟨t,ht,mt⟩ := w
    have step (n : ℤ) : (D.F ^ n) x.val < y.val := by
      rw [follow (i := fun x : D.inner a b => x.val) (g := D.F)
        (f := D.restricted ha hb) (fun _ => rfl) n x]
      exact h n
    have k : D.F t.val ≠ t.val := fun he => mt (Subtype.ext he)
    obtain ⟨u,l,r,e⟩ := D.pattern.mixed _ _ step ⟨t.val,⟨ht.1,ht.2⟩,k⟩ c
    let z : D.inner a b := ⟨u,D.icc x.property y.property ⟨l.le,r.le⟩⟩
    exact ⟨z,l,r,(D.restricted_color ha hb z).trans e⟩

  · intro x h
    obtain ⟨u,v,l,r,e⟩ := D.pattern.solid x.val (congrArg Subtype.val h)
    obtain ⟨p,lp,rp⟩ := D.chart.hits _ _ (max_lt x.property.1 (D.chart.strict l))
    obtain ⟨q,lq,rq⟩ := D.chart.hits _ _ (lt_min x.property.2 (D.chart.strict r))
    obtain ⟨ap,up⟩ := max_lt_iff.mp lp
    obtain ⟨qb,qv⟩ := lt_min_iff.mp rq
    let s : D.inner a b := ⟨p,ap,rp.trans x.property.2⟩
    let t : D.inner a b := ⟨q,x.property.1.trans lq,qb⟩
    refine ⟨s,t,D.chart.strict.lt_iff_lt.mp rp,D.chart.strict.lt_iff_lt.mp lq,?_⟩
    intro z hz
    apply Subtype.ext
    exact e z.val ⟨(D.chart.strict.lt_iff_lt.mp up).trans hz.1,
      lt_trans (show z.val < q from hz.2) (D.chart.strict.lt_iff_lt.mp qv)⟩

end Display

theorem gap_match (D : Display f) (E : Display g) (h : a < b) (k : c < d)
    (ha : Admissible f a) (hb : Admissible f b)
    (hc : Admissible g c) (hd : Admissible g d) : Transport.GapMatch f g a b c d := by
  haveI := D.inhabited h
  haveI := E.inhabited k
  obtain ⟨e,he⟩ := conjugacy (D.vivid ha hb) (E.vivid hc hd)
  let P := D.mesh h
  let Q := (E.mesh k).reindex e
  let F := P.extend Q
  have hit (t : D.inner a b) : F ((D.mesh h).e t) = (E.mesh k).e (e t) := P.extend_at Q t
  have H : clip hc hd ∘ F = F ∘ clip ha hb := by
    apply P.test ((clip hc hd).strictMono.comp F.strictMono)
      (F.strictMono.comp (clip ha hb).strictMono) ((clip hc hd).surjective.comp F.surjective)
    intro t
    change clip hc hd (F ((D.mesh h).e t)) = F (clip ha hb ((D.mesh h).e t))
    rw [hit,D.mesh_act ha hb,hit,E.mesh_act hc hd,he]
  exact ⟨F,fun x => ⟨clip ha hb x,rfl,congrArg Subtype.val (congrFun H x)⟩⟩

#print axioms gap_match
end K2180.Inflation
