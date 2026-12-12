import K55.SlopePlace
import K55.ResidueGauge

/-! Extending a global pair to coordinate spaces over the completions. -/

noncomputable section
set_option autoImplicit false
namespace K55.SlopePlace
open Finset Module Function

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (w : SlopePlace K) (b : Basis ι K V)

def coords : V →+ (ι → w.FieldAt) where
  toFun x i := w.incl (b.repr x i)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

lemma coords_apply (x : V) (i : ι) : w.coords b x i = w.incl (b.repr x i) := rfl

lemma coords_smul (a : K) (x : V) :
    w.coords b (a • x) = w.incl a • w.coords b x := by
  ext i
  simp [coords_apply,smul_eq_mul]

lemma coords_inj : Injective (w.coords b) := by
  intro x y he
  apply b.repr.injective
  ext i
  exact w.incl.injective (congrFun he i)

variable [Fintype ι]

lemma coords_basis (i : ι) : w.coords b (b i) = Pi.basisFun w.FieldAt ι i := by
  classical
  ext j
  simp [coords_apply,Pi.basisFun_apply,Finsupp.single_apply,Pi.single_apply,eq_comm]

lemma expansion (x : ι → w.FieldAt) :
    (∑ i, x i • w.coords b (b i)) = x := by
  simpa only [coords_basis,Pi.basisFun_repr] using (Pi.basisFun w.FieldAt ι).sum_repr x

def onCoords (P : V ≃+ V) (σ : w.FieldAt ≃+* w.FieldAt) :
    (ι → w.FieldAt) →+ (ι → w.FieldAt) where
  toFun x := ∑ i, σ (x i) • w.coords b (P (b i))
  map_zero' := by simp
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]

lemma onCoords_smul (P : V ≃+ V) (σ : w.FieldAt ≃+* w.FieldAt)
    (a : w.FieldAt) (x : ι → w.FieldAt) :
    w.onCoords b P σ (a • x) = σ a • w.onCoords b P σ x := by
  simp [onCoords,smul_eq_mul,map_mul,mul_smul,Finset.smul_sum]

variable (P : V ≃+ V) (α : K ≃+* K)
    (hP : ∀ (a : K) x, P (a • x) = α a • P x)
    (hα : ∀ a, w.v (α a) = w.v a)

include hP in
lemma onCoords_coords (x : V) :
    w.onCoords b P (w.extend α hα) (w.coords b x) = w.coords b (P x) := by
  have h := congrArg (fun y ↦ w.coords b (P y)) (b.sum_repr x)
  simpa only [map_sum,hP,w.coords_smul,w.extend_incl,w.coords_apply,onCoords,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk] using h

lemma invSemi {P : V ≃+ V} {α : K ≃+* K} (h : ∀ (a : K) x, P (a • x) = α a • P x)
    (a : K) (x : V) : P.symm (a • x) = α.symm a • P.symm x := by
  apply P.injective
  rw [P.apply_symm_apply,h,P.apply_symm_apply,α.apply_symm_apply]

include hP in
lemma onCoords_left :
    LeftInverse (w.onCoords b P.symm (w.extend α.symm (w.inv_iso α hα)))
      (w.onCoords b P (w.extend α hα)) := by
  intro x
  rw [← w.expansion b x,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [onCoords_smul,onCoords_smul,w.onCoords_coords b P α hP hα,
    w.onCoords_coords b P.symm α.symm (invSemi hP) (w.inv_iso α hα),P.symm_apply_apply]
  exact congrArg (fun a : w.FieldAt ↦ a • w.coords b (b i)) (w.hom_inv α hα (x i))

def liftOp (hP : ∀ (a : K) x, P (a • x) = α a • P x)
    (hα : ∀ a, w.v (α a) = w.v a) : SlopeOp w.FieldAt (ι → w.FieldAt) where
  toAddEquiv := {
    toFun := w.onCoords b P (w.extend α hα)
    invFun := w.onCoords b P.symm (w.extend α.symm (w.inv_iso α hα))
    left_inv := w.onCoords_left b P α hP hα
    right_inv := w.onCoords_left b P.symm α.symm (invSemi hP) (w.inv_iso α hα)
    map_add' := map_add _ }
  σ := w.extend α hα
  σ_norm := w.extend_norm α hα
  smul := w.onCoords_smul b P (w.extend α hα)

lemma liftOp_coords (x : V) :
    w.liftOp b P α hP hα (w.coords b x) = w.coords b (P x) :=
  w.onCoords_coords b P α hP hα x

lemma liftOp_inv_coords (x : V) :
    (w.liftOp b P α hP hα).inv (w.coords b x) = w.coords b (P.symm x) := by
  obtain ⟨y,rfl⟩ := P.surjective x
  rw [← w.liftOp_coords b P α hP hα,SlopeOp.inv_apply,P.symm_apply_apply]

lemma liftOp_comm (Q : V ≃+ V) (β : K ≃+* K)
    (hQ : ∀ (a : K) x, Q (a • x) = β a • Q x) (hβ : ∀ a, w.v (β a) = w.v a)
    (hc : ∀ a, α (β a) = β (α a))
    {q : K} (h : ∀ x, P (Q x) = q • Q (P x)) (x : ι → w.FieldAt) :
    w.liftOp b P α hP hα (w.liftOp b Q β hQ hβ x) =
      w.incl q • w.liftOp b Q β hQ hβ (w.liftOp b P α hP hα x) := by
  rw [← w.expansion b x,map_sum,map_sum,map_sum,map_sum,Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [SlopeOp.smul,SlopeOp.smul,SlopeOp.smul,SlopeOp.smul,
    w.liftOp_coords b Q β hQ hβ,w.liftOp_coords b P α hP hα,
    w.liftOp_coords b P α hP hα,w.liftOp_coords b Q β hQ hβ,h,w.coords_smul]
  change w.extend α hα (w.extend β hβ (x i)) • _ =
    _ • w.extend β hβ (w.extend α hα (x i)) • _
  rw [w.extend_commute α hα hβ hc,smul_comm]

end K55.SlopePlace
