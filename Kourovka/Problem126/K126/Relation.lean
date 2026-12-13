import K126.Vector
import K126.Lift
set_option autoImplicit false
noncomputable section
open Subgroup
namespace K126

theorem shift_conj (u w : F) : concrete.σ (u * w * u⁻¹) = concrete.σ w := by
  rw [map_mul, map_mul, map_inv, mul_comm (concrete.σ u), mul_inv_cancel_right]

instance : R.Normal := by
  constructor
  intro r hr u
  induction hr using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨w,h,he⟩ := hx
    rw [he, ← conj_pow]
    exact memR (by rwa [shift_conj])
  | one => simp
  | mul x y _ _ ix iy =>
    rw [show u * (x * y) * u⁻¹ = (u * x * u⁻¹) * (u * y * u⁻¹) by group]
    exact R.mul_mem ix iy
  | inv x _ ix =>
    rw [show u * x⁻¹ * u⁻¹ = (u * x * u⁻¹)⁻¹ by group]
    exact R.inv_mem ix

structure Charge where
  φ : F → V
  mul : ∀ {x y : F}, x ∈ R → y ∈ R → φ (x * y) = φ x + φ y
  conj : ∀ (u : F) {r : F}, r ∈ R → φ (u * r * u⁻¹) = concrete.ρ u (φ r)
  power : ∀ w : F, concrete.σ w ≠ 1 → Full (φ (w ^ 343))

theorem getCharge (φ : F → V) (hm : ∀ {x y : F}, x ∈ R → y ∈ R → φ (x * y) = φ x + φ y)
    (hv : ∀ w, concrete.σ w ≠ 1 → φ (w ^ 343) = (concrete.σ w).toAdd • vec w) :
    Nonempty Charge := by
  have h1 : φ 1 = 0 := by
    have e := hm R.one_mem R.one_mem
    rw [one_mul] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  have hi : ∀ x ∈ R, φ x⁻¹ = -φ x := by
    intro x hx
    apply eq_neg_of_add_eq_zero_left
    rw [← hm (R.inv_mem hx) hx, inv_mul_cancel, h1]
  refine ⟨⟨φ, hm, ?_, ?_⟩⟩
  · intro u r hr
    induction hr using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨w,h,he⟩ := hx
      rw [he, ← conj_pow, hv _ (by rwa [shift_conj]), shift_conj, vec_conj u w h, hv w h, map_smul]
    | one => simp [h1]
    | mul x y hx hy ix iy =>
      rw [show u * (x * y) * u⁻¹ = (u * x * u⁻¹) * (u * y * u⁻¹) by group,
        hm (Subgroup.Normal.conj_mem (H := R) _ hx _) (Subgroup.Normal.conj_mem (H := R) _ hy _),
        ix, iy, hm hx hy, map_add]
    | inv x hx ix =>
      rw [show u * x⁻¹ * u⁻¹ = (u * x * u⁻¹)⁻¹ by group,
        hi _ (Subgroup.Normal.conj_mem (H := R) _ hx _), ix, hi _ hx, map_neg]
  · intro w hw j
    rw [hv _ hw, Pi.smul_apply, smul_eq_mul]
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact mul_ne_zero (fun e => hw (congrArg Multiplicative.ofAdd e)) (vec_full w hw j)
end K126
