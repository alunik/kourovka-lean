import K55.SlopeRound

/-! The two local fields can be constructed directly from real absolute values. -/

noncomputable section
set_option autoImplicit false
namespace K55

open UniformSpace

structure SlopePlace (K : Type*) [Field K] where
  v : AbsoluteValue K ℝ
  ultra : ∀ x y, v (x+y) ≤ max (v x) (v y)
  big : ∃ x, 1 < v x
  θ : ℝ
  neg : θ < 0
  rational : ∀ a : K, a ≠ 0 → ∃ z : ℚ, Real.log (v a) = θ * z

namespace SlopePlace
variable {K : Type*} [Field K] (w : SlopePlace K)

abbrev FieldAt := w.v.Completion

def incl : K →+* w.FieldAt := Completion.coeRingHom.comp (WithAbs.equiv w.v).symm.toRingHom

lemma incl_apply (x : K) : w.incl x = (WithAbs.toAbs w.v x : w.FieldAt) := rfl

@[simp] lemma incl_norm (x : K) : ‖w.incl x‖ = w.v x := by
  rw [incl_apply,Completion.norm_coe,WithAbs.norm_toAbs_eq]

instance : NontriviallyNormedField w.FieldAt where
  non_trivial := by
    obtain ⟨x,hx⟩ := w.big
    exact ⟨w.incl x,by rwa [incl_norm]⟩

instance : IsUltrametricDist w.FieldAt := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  induction x,y using Completion.induction_on₂ with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x y =>
    rw [← Completion.coe_add,Completion.norm_coe,Completion.norm_coe,Completion.norm_coe]
    exact w.ultra x.ofAbs y.ofAbs

lemma rational_norm (x : w.FieldAt) (hx : x ≠ 0) :
    ∃ z : ℚ, Real.log ‖x‖ = w.θ * z := by
  obtain ⟨y,hy⟩ := Metric.denseRange_iff.mp Completion.denseRange_coe x ‖x‖
    (norm_pos_iff.mpr hx)
  change dist x (y : w.FieldAt) < ‖x‖ at hy
  rw [dist_eq_norm,sub_eq_add_neg] at hy
  have h := IsUltrametricDist.norm_eq_of_add_norm_lt_max
    (hy.trans_le (le_max_left ‖x‖ ‖-(y : w.FieldAt)‖))
  rw [norm_neg,Completion.norm_coe,WithAbs.norm_eq_apply_ofAbs] at h
  have hne : y.ofAbs ≠ 0 := by
    intro e
    rw [e,map_zero] at h
    exact hx (norm_eq_zero.mp h)
  rw [h]
  exact w.rational _ hne

variable (σ : K ≃+* K) (hσ : ∀ x, w.v (σ x) = w.v x)

include hσ in
lemma iso_on : Isometry (WithAbs.map w.v w.v σ.toRingHom) := by
  rw [AddMonoidHomClass.isometry_iff_norm]
  intro x
  rw [WithAbs.map_apply,WithAbs.norm_toAbs_eq,WithAbs.norm_eq_apply_ofAbs]
  exact hσ x.ofAbs

def hom (hσ : ∀ x, w.v (σ x) = w.v x) : w.FieldAt →+* w.FieldAt :=
  Completion.mapRingHom _ (w.iso_on σ hσ).continuous

lemma hom_iso : Isometry (w.hom σ hσ) := Completion.isometry_mapRingHom (w.iso_on σ hσ)

lemma hom_incl (x : K) : w.hom σ hσ (w.incl x) = w.incl (σ x) := by
  rw [hom,incl_apply,Completion.mapRingHom_coe]
  rfl

include hσ in
lemma inv_iso (x : K) : w.v (σ.symm x) = w.v x := by
  simpa using (hσ (σ.symm x)).symm

lemma hom_inv (x : w.FieldAt) :
    w.hom σ.symm (w.inv_iso σ hσ) (w.hom σ hσ x) = x := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((w.hom_iso σ.symm (w.inv_iso σ hσ)).continuous.comp (w.hom_iso σ hσ).continuous)
      continuous_id
  | ih x =>
    change w.hom _ _ (w.hom _ _ (w.incl x.ofAbs)) = w.incl x.ofAbs
    rw [w.hom_incl,w.hom_incl,σ.symm_apply_apply]

def extend (hσ : ∀ x, w.v (σ x) = w.v x) : w.FieldAt ≃+* w.FieldAt :=
  RingEquiv.ofBijective (w.hom σ hσ) ⟨(w.hom_iso σ hσ).injective,
    fun x ↦ ⟨w.hom σ.symm (w.inv_iso σ hσ) x,w.hom_inv σ.symm (w.inv_iso σ hσ) x⟩⟩

lemma extend_incl (x : K) : w.extend σ hσ (w.incl x) = w.incl (σ x) := w.hom_incl σ hσ x

lemma extend_norm (x : w.FieldAt) : ‖w.extend σ hσ x‖ = ‖x‖ :=
  ((AddMonoidHomClass.isometry_iff_norm _).mp (w.hom_iso σ hσ)) x

lemma extend_commute {τ : K ≃+* K} (hτ : ∀ x, w.v (τ x) = w.v x)
    (hc : ∀ x, σ (τ x) = τ (σ x)) (x : w.FieldAt) :
    w.extend σ hσ (w.extend τ hτ x) = w.extend τ hτ (w.extend σ hσ x) := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((w.hom_iso σ hσ).continuous.comp (w.hom_iso τ hτ).continuous)
      ((w.hom_iso τ hτ).continuous.comp (w.hom_iso σ hσ).continuous)
  | ih x =>
    change w.extend σ hσ (w.extend τ hτ (w.incl x.ofAbs)) =
      w.extend τ hτ (w.extend σ hσ (w.incl x.ofAbs))
    rw [w.extend_incl,w.extend_incl,w.extend_incl,w.extend_incl,hc]

end SlopePlace
end K55
