import Mathlib.Algebra.Group.Defs

/-! A group extension with two additive families of lifts and a crossing term. -/

namespace Amberg

/-- The two actions on the kernel and the correction for moving a U-lift past a V-lift. -/
structure Crossing (W U V : Type) [Group W] [AddCommGroup U] [AddCommGroup V] where
  X : U → W → W
  Y : V → W → W
  K : U → V → W
  X_zero : ∀ w, X 0 w = w
  Y_zero : ∀ w, Y 0 w = w
  X_add : ∀ u x w, X (u + x) w = X u (X x w)
  Y_add : ∀ v y w, Y (v + y) w = Y v (Y y w)
  X_one : ∀ u, X u 1 = 1
  Y_one : ∀ v, Y v 1 = 1
  X_mul : ∀ u a b, X u (a * b) = X u a * X u b
  Y_mul : ∀ v a b, Y v (a * b) = Y v a * Y v b
  K_zero_left : ∀ v, K 0 v = 1
  K_zero_right : ∀ u, K u 0 = 1
  XY : ∀ u v w, X u (Y v w) * K u v = K u v * Y v (X u w)
  K_add_left : ∀ u x v, K (u + x) v = X u (K x v) * K u v
  K_add_right : ∀ u v y, K u (v + y) = K u v * Y v (K u y)

variable {W U V : Type} [Group W] [AddCommGroup U] [AddCommGroup V]

/-- Normal form with the kernel element first, then the V-lift and the U-lift. -/
@[ext] structure ExtG (C : Crossing W U V) where
  w : W
  v : V
  u : U

namespace ExtG

variable {C : Crossing W U V}

private def combine (a b : ExtG C) : ExtG C :=
  ⟨a.w * C.Y a.v (C.X a.u b.w) * C.Y a.v (C.K a.u b.v), a.v + b.v, a.u + b.u⟩

/-- Move the crossing term past one factor in a right-associated product. -/
private theorem move (C : Crossing W U V) (u : U) (v y : V) (a b : W) :
    C.Y v (C.K u y) * (C.Y v (C.Y y (C.X u a)) * b) =
      C.Y v (C.X u (C.Y y a)) * (C.Y v (C.K u y) * b) := by
  rw [← mul_assoc, ← C.Y_mul, ← C.XY, C.Y_mul, mul_assoc]

private theorem cancelPair (a b : W) : (a * b)⁻¹ * a * b = 1 := by
  rw [mul_assoc, inv_mul_cancel]

instance : Group (ExtG C) where
  mul := combine
  one := ⟨1, 0, 0⟩
  inv a := ⟨(C.Y (-a.v) (C.X (-a.u) a.w) * C.Y (-a.v) (C.K (-a.u) a.v))⁻¹, -a.v, -a.u⟩
  mul_assoc a b d := by
    change combine (combine a b) d = combine a (combine b d)
    apply ExtG.ext
    · simp only [combine, C.X_add, C.Y_add, C.K_add_left, C.K_add_right,
        C.X_mul, C.Y_mul, mul_assoc, move C]
    · exact add_assoc a.v b.v d.v
    · exact add_assoc a.u b.u d.u
  one_mul a := by
    change combine ⟨1, 0, 0⟩ a = a
    simp only [combine, C.X_zero, C.Y_zero, C.K_zero_left, one_mul, mul_one, zero_add]
  mul_one a := by
    change combine a ⟨1, 0, 0⟩ = a
    simp only [combine, C.X_one, C.Y_one, C.K_zero_right, mul_one, add_zero]
  inv_mul_cancel a := by
    apply ExtG.ext
    · exact cancelPair (C.Y (-a.v) (C.X (-a.u) a.w)) (C.Y (-a.v) (C.K (-a.u) a.v))
    · exact neg_add_cancel a.v
    · exact neg_add_cancel a.u

end ExtG
end Amberg
