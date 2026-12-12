import K2014.Laws

/-!
Coordinates for the exponent-three test group B.

An element is (q,m), where q = 1 + u e₁ + v e₂ + w e₁e₂ is a unit of the
exterior algebra and m = a + b e₁ + c e₂ + d e₁e₂ belongs to its additive
group. The multiplication below is (q,m)(r,n) = (qr,m+qn).
-/

namespace K2014.Model

@[ext] structure B where
  u : ZMod 3
  v : ZMod 3
  w : ZMod 3
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  d : ZMod 3
  deriving DecidableEq

namespace B

instance : Mul B where
  mul x y := ⟨x.u + y.u, x.v + y.v, x.w + y.w + x.u * y.v - x.v * y.u,
    x.a + y.a, x.b + y.b + x.u * y.a, x.c + y.c + x.v * y.a,
    x.d + y.d + x.w * y.a + x.u * y.c - x.v * y.b⟩

instance : Inv B where
  inv x := ⟨-x.u, -x.v, -x.w, -x.a, -x.b + x.u * x.a, -x.c + x.v * x.a,
    -x.d + x.w * x.a + x.u * x.c - x.v * x.b⟩

instance : One B := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

theorem mul_def (x y : B) :
    x * y = ⟨x.u + y.u, x.v + y.v, x.w + y.w + x.u * y.v - x.v * y.u,
      x.a + y.a, x.b + y.b + x.u * y.a, x.c + y.c + x.v * y.a,
      x.d + y.d + x.w * y.a + x.u * y.c - x.v * y.b⟩ := rfl

theorem inv_def (x : B) :
    x⁻¹ = ⟨-x.u, -x.v, -x.w, -x.a, -x.b + x.u * x.a, -x.c + x.v * x.a,
      -x.d + x.w * x.a + x.u * x.c - x.v * x.b⟩ := rfl

theorem one_def : (1 : B) = ⟨0, 0, 0, 0, 0, 0, 0⟩ := rfl

instance : Group B where
  one_mul x := by apply B.ext <;> simp [mul_def, one_def]
  mul_one x := by apply B.ext <;> simp [mul_def, one_def]
  inv_mul_cancel x := by
    apply B.ext <;> simp [mul_def, inv_def, one_def] <;> ring
  mul_assoc x y z := by
    apply B.ext <;> simp only [mul_def] <;> ring

theorem cube (x : B) : x ^ 3 = 1 := by
  calc
    x ^ 3 = ⟨3 * x.u, 3 * x.v, 3 * x.w, 3 * x.a,
        3 * (x.b + x.u * x.a), 3 * (x.c + x.v * x.a),
        3 * (x.d + x.w * x.a + x.u * x.c - x.v * x.b)⟩ := by
      rw [pow_succ, pow_two]
      apply B.ext <;> simp only [mul_def] <;> ring
    _ = 1 := by simp only [show (3 : ZMod 3) = 0 by decide, zero_mul, one_def]

/-- The two degree-one coordinates are sufficient to compute the triple. -/
theorem cm_eq (x y : B) :
    cm x y = ⟨0, 0, 2 * (x.u * y.v - x.v * y.u), 0,
      x.u * y.a - y.u * x.a, x.v * y.a - y.v * x.a,
      x.w * y.a - y.w * x.a + x.u * y.c - x.v * y.b - y.u * x.c + y.v * x.b -
        2 * (x.u * y.v - x.v * y.u) * (x.a + y.a)⟩ := by
  apply B.ext <;> simp only [cm, mul_def, inv_def] <;> ring

/-- Minus the determinant on the additive coordinates (u,v,a). -/
def volume (x y z : B) : ZMod 3 :=
  -(x.u * y.v - x.v * y.u) * z.a - z.u * (x.v * y.a - y.v * x.a) +
    z.v * (x.u * y.a - y.u * x.a)

def top (t : ZMod 3) : B := ⟨0, 0, 0, 0, 0, 0, t⟩

theorem tr_eq (x y z : B) : tr x y z = top (volume x y z) := by
  rw [tr, cm_eq x y, cm_eq]
  simp [top, volume, show (2 : ZMod 3) = -1 by decide]

theorem laws : Laws B where
  ninth x := by rw [show 9 = 3 * 3 from rfl, pow_mul, cube]
  met x y z w := by
    rw [cm_eq, cm_eq]
    apply B.ext <;> simp [mul_def] <;> ring
  cube x y := by simp only [cube, cm, one_mul, inv_one, mul_one, mul_inv_cancel]
  cubeCent x y z := by rw [cube]; exact Commute.one_left _
  cent x y z w := by
    rw [tr_eq]
    apply B.ext <;> simp [top, mul_def]
    ring
  exp x y z := cube _
  mul x y z w := by
    rw [tr_eq, tr_eq, tr_eq]
    apply B.ext <;> simp [top, volume, mul_def]
    ring
  swap x y z := by
    rw [tr_eq, tr_eq]
    apply B.ext <;> simp [top, volume, inv_def]
    ring
  rot x y z := by
    rw [tr_eq, tr_eq]
    apply B.ext <;> simp [top, volume]
    ring

end B
end K2014.Model
