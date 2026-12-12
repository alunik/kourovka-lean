import K55.Example
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! The cyclic extension of the Heisenberg group, its generators and its subnormal series. -/

noncomputable section

namespace K55
open Multiplicative (ofAdd toAdd)
open SemidirectProduct

def tauAction : Multiplicative ℤ →* MulAut H := zpowersHom _ H.τ

abbrev Γ := H ⋊[tauAction] Multiplicative ℤ

namespace Γ

def ι : H →* Γ := inl

def T : Γ := inr (ofAdd 1)
def X : Γ := ι H.X
def Y : Γ := ι H.Y
def Z : Γ := ι H.Z

lemma T_zpow (n : ℤ) : T^n = inr (ofAdd n) :=
  (MonoidHom.apply_mint Γ inr (ofAdd n)).symm

lemma ι_tau_zpow (n : ℤ) (h : H) : ι ((H.τ^n) h) = T^n * ι h * (T^n)⁻¹ := by
  rw [T_zpow, ← map_inv]
  exact inl_aut (φ := tauAction) (ofAdd n) h

lemma ι_tau (h : H) : ι (H.τ h) = T * ι h * T⁻¹ := by
  simpa using ι_tau_zpow 1 h

lemma ι_tau_pow (n : ℕ) (h : H) : ι ((H.τ^n) h) = T^n * ι h * (T^n)⁻¹ := by
  simpa using ι_tau_zpow (n : ℤ) h

lemma induction_for_subgroup (S : Subgroup Γ) (hx : X ∈ S) (ht : T ∈ S) (g : Γ) : g ∈ S := by
  have hy : Y ∈ S := by
    have e : X^2 * Y = T * X * T⁻¹ := by
      simpa only [H.τ_X, map_mul, map_pow, X, Y] using ι_tau H.X
    have hxy := S.mul_mem (S.mul_mem ht hx) (S.inv_mem ht)
    rw [← e] at hxy
    simpa using S.mul_mem (S.inv_mem (S.pow_mem hx 2)) hxy
  have hz : Z ∈ S := by
    rw [Z, H.Z_eq, map_mul, map_mul, map_mul, map_inv, map_inv]
    exact S.mul_mem (S.mul_mem (S.mul_mem hy hx) (S.inv_mem hy)) (S.inv_mem hx)
  have hil (h : H) : ι h ∈ S := by
    rw [← H.normalForm h, map_mul, map_mul, map_zpow, map_zpow, map_zpow]
    exact S.mul_mem (S.mul_mem (S.zpow_mem hx _) (S.zpow_mem hy _)) (S.zpow_mem hz _)
  have hir : (inr g.right : Γ) ∈ S := by
    rw [MonoidHom.apply_mint]
    exact S.zpow_mem ht _
  rw [← inl_left_mul_inr_right g]
  exact S.mul_mem (hil _) hir

private def tCoord : Γ →* Multiplicative ℤ := rightHom

private lemma tCoord_ker (u : tCoord.ker) : u.val.right = 1 := u.property

private def yCoord : tCoord.ker →* Multiplicative ℤ where
  toFun u := ofAdd u.val.left.y
  map_one' := rfl
  map_mul' u v := by
    change ofAdd (u.val * v.val).left.y = ofAdd u.val.left.y * ofAdd v.val.left.y
    rw [mul_left, tCoord_ker, map_one, MulAut.one_apply, H.mul_y, ofAdd_add]

private lemma yCoord_ker (u : yCoord.ker) : u.val.val.left.y = 0 := by
  have e : ofAdd u.val.val.left.y = 1 := u.property
  exact congrArg toAdd e

private def xCoord : yCoord.ker →* Multiplicative ℤ where
  toFun u := ofAdd u.val.val.left.x
  map_one' := rfl
  map_mul' u v := by
    change ofAdd (u.val.val * v.val.val).left.x = ofAdd u.val.val.left.x * ofAdd v.val.val.left.x
    rw [mul_left, tCoord_ker, map_one, MulAut.one_apply, H.mul_x, ofAdd_add]

private lemma xCoord_ker (u : xCoord.ker) : u.val.val.val.left.x = 0 := by
  have e : ofAdd u.val.val.val.left.x = 1 := u.property
  exact congrArg toAdd e

private def zCoord : xCoord.ker →* Multiplicative ℤ where
  toFun u := ofAdd u.val.val.val.left.z
  map_one' := rfl
  map_mul' u v := by
    change ofAdd (u.val.val.val * v.val.val.val).left.z =
      ofAdd u.val.val.val.left.z * ofAdd v.val.val.val.left.z
    rw [mul_left, tCoord_ker, map_one, MulAut.one_apply, H.mul_z, yCoord_ker, zero_mul,
      add_zero, ofAdd_add]

theorem polycyclic :
    ∃ (p : Γ →* Multiplicative ℤ) (q : p.ker →* Multiplicative ℤ)
      (r : q.ker →* Multiplicative ℤ), IsCyclic r.ker := by
  refine ⟨tCoord, yCoord, xCoord, isCyclic_of_injective zCoord ?_⟩
  intro u v e
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply SemidirectProduct.ext
  · apply H.ext
    · rw [xCoord_ker, xCoord_ker]
    · rw [yCoord_ker, yCoord_ker]
    · exact congrArg toAdd e
  · rw [tCoord_ker, tCoord_ker]

end Γ
end K55
