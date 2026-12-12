import K55.ExampleGamma
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.NormNum

/-!
A sequence model for the cyclic module. The second index corresponds to t = -2^j,
so that multiplication by t and by 1-t are both invertible on the entire space.
The first index records the summand in the induced representation.
-/

noncomputable section

namespace K55.Model
open Multiplicative (ofAdd toAdd)

abbrev Row := Multiplicative (ℤ → ℚ)
abbrev Space := ℤ → ℤ → ℚ

private def scale (c : ℤ → ℚ) (hc : ∀ j, c j ≠ 0) : MulAut Row where
  toFun f := ofAdd fun j => c j * f.toAdd j
  invFun f := ofAdd fun j => (c j)⁻¹ * f.toAdd j
  left_inv f := by
    apply Multiplicative.ext
    funext j
    exact inv_mul_cancel_left₀ (hc j) (f.toAdd j)
  right_inv f := by
    apply Multiplicative.ext
    funext j
    exact mul_inv_cancel_left₀ (hc j) (f.toAdd j)
  map_mul' f g := by
    apply Multiplicative.ext
    funext j
    exact mul_add (c j) (f.toAdd j) (g.toAdd j)

private def shift : MulAut Row where
  toFun f := ofAdd fun j => f.toAdd (j+1)
  invFun f := ofAdd fun j => f.toAdd (j-1)
  left_inv f := by
    apply Multiplicative.ext
    funext j
    change f.toAdd (j - 1 + 1) = f.toAdd j
    rw [sub_add_cancel]
  right_inv f := by
    apply Multiplicative.ext
    funext j
    change f.toAdd (j + 1 - 1) = f.toAdd j
    rw [add_sub_cancel_right]
  map_mul' _ _ := rfl

private def xOp : MulAut Row :=
  scale (fun j => -(2:ℚ)^j) fun j => neg_ne_zero.mpr (zpow_pos (by norm_num : (0:ℚ) < 2) j).ne'

private def yOp : MulAut Row :=
  scale (fun j => 1 + (2:ℚ)^j)
    (fun j => (add_pos zero_lt_one (zpow_pos (by norm_num : (0:ℚ) < 2) j)).ne') * shift

private def zOp : MulAut Row := scale (fun _ => 2) (by intro j; norm_num)

private lemma yx : yOp * xOp = zOp * xOp * yOp := by
  apply MulEquiv.ext
  intro f
  apply Multiplicative.ext
  funext j
  change (1 + (2:ℚ)^j) * (-(2:ℚ)^(j+1) * f.toAdd (j+1)) =
    2 * (-(2:ℚ)^j * ((1 + (2:ℚ)^j) * f.toAdd (j+1)))
  rw [zpow_add_one₀ (by norm_num : (2:ℚ) ≠ 0)]
  ring

private lemma zx : Commute zOp xOp := by
  show zOp * xOp = xOp * zOp
  apply MulEquiv.ext
  intro f
  apply Multiplicative.ext
  funext j
  exact mul_left_comm 2 (-(2:ℚ)^j) (f.toAdd j)

private lemma zy : Commute zOp yOp := by
  show zOp * yOp = yOp * zOp
  apply MulEquiv.ext
  intro f
  apply Multiplicative.ext
  funext j
  exact mul_left_comm 2 (1 + (2:ℚ)^j) (f.toAdd (j+1))

private def sim : H →* MulAut Row := H.lift xOp yOp zOp yx zx zy

private lemma sim_Z (f : Row) : sim H.Z f = f * f := by
  rw [sim, H.lift_Z]
  apply Multiplicative.ext
  funext j
  exact two_mul (f.toAdd j)

private def row (f : Multiplicative Space) (n : ℤ) : Row := ofAdd (f.toAdd n)

private lemma row_ext {f g : Multiplicative Space} (e : ∀ n, row f n = row g n) : f = g := by
  apply Multiplicative.ext
  funext n
  exact congrArg toAdd (e n)

private lemma row_mul (f g : Multiplicative Space) (n : ℤ) :
    row (f*g) n = row f n * row g n := rfl

private def applyG (g : Γ) (f : Multiplicative Space) : Multiplicative Space :=
  ofAdd fun n => (sim ((H.τ^(-n)) g.left) (row f (n - g.right.toAdd))).toAdd

private lemma row_applyG (g : Γ) (f : Multiplicative Space) (n : ℤ) :
    row (applyG g f) n = sim ((H.τ^(-n)) g.left) (row f (n - g.right.toAdd)) := rfl

private lemma applyG_one (f : Multiplicative Space) : applyG 1 f = f := by
  apply row_ext
  intro n
  simp [row_applyG]

private lemma applyG_mul (g h : Γ) (f : Multiplicative Space) :
    applyG (g*h) f = applyG g (applyG h f) := by
  apply row_ext
  intro n
  have e : (H.τ ^ (-n)) (tauAction g.right h.left) =
      (H.τ ^ (-(n - g.right.toAdd))) h.left := by
    change (H.τ ^ (-n)) ((H.τ ^ g.right.toAdd) h.left) = _
    rw [← MulAut.mul_apply, ← zpow_add, show -n + g.right.toAdd = -(n - g.right.toAdd) by ring]
  rw [row_applyG, row_applyG, row_applyG, SemidirectProduct.mul_left,
    SemidirectProduct.mul_right, toAdd_mul, map_mul (H.τ ^ (-n)), e,
    map_mul sim, MulAut.mul_apply, sub_add_eq_sub_sub]

def ρ : Γ →* MulAut (Multiplicative Space) where
  toFun g := {
    toFun := applyG g
    invFun := applyG g⁻¹
    left_inv := by intro f; rw [← applyG_mul, inv_mul_cancel, applyG_one]
    right_inv := by intro f; rw [← applyG_mul, mul_inv_cancel, applyG_one]
    map_mul' := by
      intro f t
      apply row_ext
      intro n
      rw [row_mul, row_applyG, row_applyG, row_applyG, row_mul, map_mul] }
  map_one' := MulEquiv.ext applyG_one
  map_mul' g h := MulEquiv.ext (applyG_mul g h)

private lemma row_ι (h : H) (f : Multiplicative Space) (n : ℤ) :
    row (ρ (Γ.ι h) f) n = sim ((H.τ^(-n)) h) (row f n) := by
  change row (applyG (Γ.ι h) f) n = _
  simp [row_applyG, Γ.ι]

theorem ρ_Z (f : Multiplicative Space) : ρ Γ.Z f = f * f := by
  apply row_ext
  intro n
  rw [Γ.Z, row_ι, H.τ_zpow_Z, sim_Z, row_mul]

def base : Multiplicative Space := ofAdd fun n _ => if n = 0 then 1 else 0

theorem base_ne_one : base ≠ 1 := by
  intro e
  have h := congrArg (fun f : Multiplicative Space => f.toAdd 0 0) e
  change (1 : ℚ) = 0 at h
  exact one_ne_zero h

theorem base_rel : base = ρ Γ.X base * ρ Γ.Y base := by
  apply row_ext
  intro n
  rw [row_mul, Γ.X, Γ.Y, row_ι, row_ι]
  by_cases hn : n = 0
  · subst n
    rw [neg_zero, zpow_zero, MulAut.one_apply, MulAut.one_apply, sim, H.lift_X, H.lift_Y]
    apply Multiplicative.ext
    funext j
    change (1:ℚ) = -(2:ℚ)^j * 1 + (1 + (2:ℚ)^j) * 1
    ring
  · have e : row base n = 1 := by
      apply Multiplicative.ext
      funext j
      change (if n = 0 then (1:ℚ) else 0) = 0
      simp [hn]
    rw [e, map_one, map_one, one_mul]

end K55.Model
