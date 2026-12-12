import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-! The integral Heisenberg group in ordered coordinates and its hyperbolic automorphism. -/

namespace K55

@[ext] structure H where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

namespace H

instance : One H := ⟨⟨0, 0, 0⟩⟩
instance : Mul H := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.y * b.x⟩⟩
instance : Inv H := ⟨fun a => ⟨-a.x, -a.y, -a.z + a.y * a.x⟩⟩

@[simp] lemma one_x : (1 : H).x = 0 := rfl
@[simp] lemma one_y : (1 : H).y = 0 := rfl
@[simp] lemma one_z : (1 : H).z = 0 := rfl
@[simp] lemma mul_x (a b : H) : (a*b).x = a.x + b.x := rfl
@[simp] lemma mul_y (a b : H) : (a*b).y = a.y + b.y := rfl
@[simp] lemma mul_z (a b : H) : (a*b).z = a.z + b.z + a.y * b.x := rfl
@[simp] lemma inv_x (a : H) : a⁻¹.x = -a.x := rfl
@[simp] lemma inv_y (a : H) : a⁻¹.y = -a.y := rfl
@[simp] lemma inv_z (a : H) : a⁻¹.z = -a.z + a.y * a.x := rfl

instance : Group H where
  mul_assoc a b c := by apply H.ext <;> simp <;> ring
  one_mul a := by apply H.ext <;> simp
  mul_one a := by apply H.ext <;> simp
  inv_mul_cancel a := by apply H.ext <;> simp

def X : H := ⟨1, 0, 0⟩
def Y : H := ⟨0, 1, 0⟩
def Z : H := ⟨0, 0, 1⟩

lemma YX : Y * X = Z * X * Y := by decide
lemma Z_commute (h : H) : Commute Z h := by
  show Z * h = h * Z
  ext <;> simp [Z, add_comm]

lemma X_zpow (a : ℤ) : X ^ a = (⟨a,0,0⟩ : H) := by
  induction a using Int.induction_on with
  | zero => exact zpow_zero X
  | succ i ih => rw [zpow_add_one, ih]; ext <;> simp [X]
  | pred i ih => rw [zpow_sub_one, ih]; ext <;> simp [X, sub_eq_add_neg]

lemma Y_zpow (a : ℤ) : Y ^ a = (⟨0,a,0⟩ : H) := by
  induction a using Int.induction_on with
  | zero => exact zpow_zero Y
  | succ i ih => rw [zpow_add_one, ih]; ext <;> simp [Y]
  | pred i ih => rw [zpow_sub_one, ih]; ext <;> simp [Y, sub_eq_add_neg]

lemma Z_zpow (a : ℤ) : Z ^ a = (⟨0,0,a⟩ : H) := by
  induction a using Int.induction_on with
  | zero => exact zpow_zero Z
  | succ i ih => rw [zpow_add_one, ih]; ext <;> simp [Z]
  | pred i ih => rw [zpow_sub_one, ih]; ext <;> simp [Z, sub_eq_add_neg]

lemma normalForm (h : H) : X ^ h.x * Y ^ h.y * Z ^ h.z = h := by
  rw [X_zpow, Y_zpow, Z_zpow]
  ext <;> simp

lemma Z_eq : Z = Y * X * Y⁻¹ * X⁻¹ := by decide

section Lift

variable {B : Type*} [Group B] {u v w : B}

private lemma swap_reverse (e : v * u = w * u * v) : u * v = w⁻¹ * v * u := by
  rw [mul_assoc w⁻¹, e, mul_assoc w, inv_mul_cancel_left]

private lemma swap_power (e : v * u = w * u * v) (c : Commute w u) (a : ℤ) :
    v * u^a = w^a * u^a * v := by
  have k : SemiconjBy v u (w * u) := e
  rw [← c.mul_zpow]
  exact k.zpow_right a

lemma swap_zpow (e : v * u = w * u * v) (cu : Commute w u) (cv : Commute w v)
    (a b : ℤ) : v^b * u^a = w^(b*a) * u^a * v^b := by
  have j := swap_power (swap_reverse e) cv.inv_left b
  have k := swap_reverse j
  rw [inv_zpow, inv_inv] at k
  rw [zpow_mul]
  exact swap_power k (cu.zpow_left b) a

def lift (u v w : B) (e : v * u = w * u * v) (cu : Commute w u) (cv : Commute w v) :
    H →* B where
  toFun h := u ^ h.x * v ^ h.y * w ^ h.z
  map_one' := by simp
  map_mul' a b := by
    simp only [mul_x, mul_y, mul_z, zpow_add, mul_assoc]
    rw [(cu.zpow_zpow a.z b.x).left_comm, (cv.zpow_zpow a.z b.y).left_comm,
      ← mul_assoc (v ^ a.y) (u ^ b.x), swap_zpow e cu cv]
    simp only [mul_assoc]
    rw [(cu.zpow_zpow (a.y*b.x) b.x).left_comm,
      (cv.zpow_zpow (a.y*b.x) a.y).left_comm,
      (cv.zpow_zpow (a.y*b.x) b.y).left_comm,
      ← mul_assoc (w^a.z) (w^b.z), ← zpow_add w a.z b.z,
      zpow_mul_comm w (a.z+b.z) (a.y*b.x)]

@[simp] lemma lift_X (e : v * u = w * u * v) (cu : Commute w u) (cv : Commute w v) :
    lift u v w e cu cv X = u := by simp [lift, X]

@[simp] lemma lift_Y (e : v * u = w * u * v) (cu : Commute w u) (cv : Commute w v) :
    lift u v w e cu cv Y = v := by simp [lift, Y]

@[simp] lemma lift_Z (e : v * u = w * u * v) (cu : Commute w u) (cv : Commute w v) :
    lift u v w e cu cv Z = w := by simp [lift, Z]

end Lift

def exps (h : H) : ℤ × ℤ := (h.x, h.y)
def D (p : ℤ × ℤ) : ℤ × ℤ := (2*p.1 + p.2, p.1 + p.2)

@[simp] lemma exps_mul (a b : H) : exps (a*b) = exps a + exps b := rfl
@[simp] lemma exps_one : exps 1 = (0,0) := rfl
@[simp] lemma exps_X : exps X = (1,0) := rfl
@[simp] lemma exps_Y : exps Y = (0,1) := rfl
@[simp] lemma exps_Z : exps Z = (0,0) := rfl

@[simp] lemma exps_zpow (h : H) (a : ℤ) :
    exps (h^a) = (a * h.x, a * h.y) := by
  induction a using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, exps_mul, ih]
    ext <;> simp [exps, add_mul]
  | pred i ih =>
    rw [zpow_sub_one, exps_mul, ih]
    ext <;> simp [exps, add_mul, sub_eq_add_neg]

private def tauMap : H →* H :=
  lift (X^2 * Y) (X * Y) Z (by decide) (Z_commute _) (Z_commute _)

private lemma exps_tauMap (h : H) : exps (tauMap h) = D (exps h) := by
  change exps ((X^2 * Y)^h.x * (X * Y)^h.y * Z^h.z) = _
  rw [exps_mul, exps_mul, exps_zpow, exps_zpow, exps_zpow]
  ext <;> simp [X, Y, Z, D, exps, pow_two]
  ring

private lemma tauMap_bijective : Function.Bijective tauMap := by
  have tx : tauMap X = X^2 * Y := by simp [tauMap]
  have ty : tauMap Y = X * Y := by simp [tauMap]
  have tz : tauMap Z = Z := by simp [tauMap]
  constructor
  · apply (injective_iff_map_eq_one _).2
    intro h hh
    have t := exps_tauMap h
    rw [hh] at t
    simp [D, exps] at t
    have hx : h.x = 0 := by omega
    have hy : h.y = 0 := by omega
    have k := normalForm h
    rw [hx, hy, zpow_zero, zpow_zero, one_mul, one_mul] at k
    rw [← k, map_zpow, tz, k] at hh
    exact hh
  · have hx : X ∈ tauMap.range := by
      refine ⟨X * Y⁻¹, ?_⟩
      rw [map_mul, map_inv, tx, ty, pow_two, mul_assoc X X, mul_inv_cancel_right]
    have hy : Y ∈ tauMap.range := by
      have hxy : X * Y ∈ tauMap.range := ⟨Y, ty⟩
      simpa using tauMap.range.mul_mem (tauMap.range.inv_mem hx) hxy
    have hz : Z ∈ tauMap.range := ⟨Z, tz⟩
    intro h
    change h ∈ tauMap.range
    rw [← normalForm h]
    exact tauMap.range.mul_mem
      (tauMap.range.mul_mem (tauMap.range.zpow_mem hx _) (tauMap.range.zpow_mem hy _))
      (tauMap.range.zpow_mem hz _)

noncomputable def τ : MulAut H := MulEquiv.ofBijective tauMap tauMap_bijective

@[simp] lemma τ_X : τ X = X^2 * Y := by change tauMap X = _; simp [tauMap]
@[simp] lemma τ_Y : τ Y = X * Y := by change tauMap Y = _; simp [tauMap]
@[simp] lemma τ_Z : τ Z = Z := by change tauMap Z = _; simp [tauMap]
lemma exps_τ (h : H) : exps (τ h) = D (exps h) := exps_tauMap h

lemma exps_τ_pow (n : ℕ) (h : H) : exps ((τ^n) h) = (D^[n]) (exps h) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', MulAut.mul_apply, exps_τ, ih, Function.iterate_succ_apply']

lemma τ_zpow_Z (n : ℤ) : (τ^n) Z = Z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, MulAut.mul_apply, τ_Z, ih]
  | pred i ih =>
    have h : τ⁻¹ Z = Z := by
      have e := MulAut.inv_apply_self H τ Z
      rwa [τ_Z] at e
    rw [zpow_sub_one, MulAut.mul_apply, h, ih]

end H
end K55
