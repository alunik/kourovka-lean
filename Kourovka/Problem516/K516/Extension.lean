import K516.OrbitDef
import K516.GraphDef

/-! Extending homomorphisms over a free orbit of generators. -/

noncomputable section
namespace K516.Orbit
variable {J G : Type} [Group J] [Group G]
variable (V : Subgroup J) (f : J →* G) (c : G)
variable (h : ∀ v ∈ V, Commute (f v) c)

include h in
private theorem well : ∀ a b : J, QuotientGroup.leftRel V a b →
    f a * c * (f a)⁻¹ = f b * c * (f b)⁻¹ := by
  intro a b hab
  have hv := (h _ (QuotientGroup.leftRel_apply.mp hab)).mul_inv_cancel
  rw [map_mul,map_inv] at hv
  calc
    f a * c * (f a)⁻¹ =
        f a * ((f a)⁻¹ * f b * c * ((f a)⁻¹ * f b)⁻¹) * (f a)⁻¹ := by rw [hv]
    _ = _ := by group

private def onCosets : J ⧸ V → G :=
  Quotient.lift (fun a => f a * c * (f a)⁻¹) (well V f c h)

def extend : H V →* G := SemidirectProduct.lift (FreeGroup.lift (onCosets V f c h)) f (by
  intro a
  apply FreeGroup.ext_hom
  intro w
  induction w using QuotientGroup.induction_on with
  | H z =>
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, act, shift_of, FreeGroup.lift_apply_of,
      MulAut.conj_apply]
    change f (a*z) * c * (f (a*z))⁻¹ = f a * (f z * c * (f z)⁻¹) * (f a)⁻¹
    rw [map_mul]
    group)

@[simp] theorem extend_base (a : J) : extend V f c h (base V a) = f a :=
  SemidirectProduct.lift_inr _ _ _ _

theorem extend_e (a : J) : extend V f c h (e V a) = f a * c * (f a)⁻¹ := by
  rw [extend,e,SemidirectProduct.lift_inl,FreeGroup.lift_apply_of]
  rfl

@[simp] theorem extend_one : extend V f c h (e V 1) = c := by simp [extend_e]

theorem hom_ext {g k : H V →* G} (hbase : g.comp (base V) = k.comp (base V))
    (hc : g (e V 1) = k (e V 1)) : g = k := by
  apply SemidirectProduct.hom_ext _ hbase
  apply FreeGroup.ext_hom
  intro w
  induction w using QuotientGroup.induction_on with
  | H z =>
    change g (e V z) = k (e V z)
    have he : e V z = base V z * e V 1 * (base V z)⁻¹ := by simpa using e_mul V z 1
    have hh : g (base V z) = k (base V z) := DFunLike.congr_fun hbase z
    rw [he,map_mul,map_mul,map_mul,map_mul,map_inv,map_inv,hh,hc]

theorem comm_base (v : J) (hv : v ∈ V) : Commute (base V v) (e V 1) := by
  have he : e V 1 = e V (v*1) := e_eq _ (QuotientGroup.eq.mpr (by simpa using hv))
  rw [e_mul] at he
  exact (mul_inv_eq_iff_eq_mul.mp he.symm)

end K516.Orbit
