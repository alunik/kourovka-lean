import K544.BaseParity

/-! The group before taking the parity quotient. -/

noncomputable section
namespace K544.Base

variable {k : ℕ} {H : Type} [Group H] (A : Actor k H)

@[ext] structure Up (A : Actor k H) where
  h : H
  u : Lamps H
  z : Lamps H

instance : One (Up A) := ⟨⟨1, 0, 0⟩⟩

instance : Mul (Up A) := ⟨fun x y =>
  ⟨x.h * y.h,
    fun a => x.u a + y.u (x.h⁻¹ * a),
    fun a => x.z a + y.z (x.h⁻¹ * a) + x.u a * y.u (x.h⁻¹ * (a * A.d))⟩⟩

instance : Inv (Up A) := ⟨fun x =>
  ⟨x.h⁻¹,
    fun a => x.u (x.h * a),
    fun a => x.z (x.h * a) + x.u (x.h * a) * x.u (x.h * (a * A.d))⟩⟩

variable {A}

@[simp] theorem h_one : (1 : Up A).h = 1 := rfl
@[simp] theorem u_one : (1 : Up A).u = 0 := rfl
@[simp] theorem z_one : (1 : Up A).z = 0 := rfl
@[simp] theorem h_mul (x y : Up A) : (x*y).h = x.h*y.h := rfl
@[simp] theorem u_mul (x y : Up A) (a : H) :
    (x*y).u a = x.u a + y.u (x.h⁻¹ * a) := rfl
@[simp] theorem z_mul (x y : Up A) (a : H) :
    (x*y).z a = x.z a + y.z (x.h⁻¹ * a) + x.u a * y.u (x.h⁻¹ * (a * A.d)) := rfl
@[simp] theorem h_inv (x : Up A) : (x⁻¹).h = x.h⁻¹ := rfl
@[simp] theorem u_inv (x : Up A) (a : H) : (x⁻¹).u a = x.u (x.h * a) := rfl
@[simp] theorem z_inv (x : Up A) (a : H) :
    (x⁻¹).z a = x.z (x.h * a) + x.u (x.h * a) * x.u (x.h * (a * A.d)) := rfl

variable (A)

instance : Group (Up A) where
  mul_assoc x y z := by
    apply Up.ext
    · simp [mul_assoc]
    · funext a
      simp [mul_assoc, add_assoc]
    · funext a
      simp only [z_mul, h_mul, u_mul, mul_inv_rev, mul_assoc]
      ring
  one_mul x := by
    apply Up.ext
    · simp
    · funext a
      simp
    · funext a
      simp
  mul_one x := by
    apply Up.ext
    · simp
    · funext a
      simp
    · funext a
      simp
  inv_mul_cancel x := by
    apply Up.ext
    · simp
    · funext a
      simp [twice]
    · funext a
      simp only [z_mul, z_inv, h_inv, u_inv, inv_inv, z_one, Pi.zero_apply]
      rw [add_comm (x.z _ + _) (x.z _), ← add_assoc, twice, zero_add, twice]

def proj : Up A →* H where
  toFun := Up.h
  map_one' := rfl
  map_mul' _ _ := rfl

def tail (z : Lamps H) : Up A := ⟨1, 0, z⟩

@[simp] theorem tail_mul (z w : Lamps H) : tail A z * tail A w = tail A (z+w) := by
  apply Up.ext
  · simp [tail]
  · funext a
    simp [tail]
  · funext a
    simp [tail]

@[simp] theorem tail_zero : tail A 0 = 1 := rfl

theorem tail_sq (z : Lamps H) : tail A z * tail A z = 1 := by
  rw [tail_mul, show z+z = 0 from funext (fun a => twice (z a)), tail_zero]

theorem tail_inv (z : Lamps H) : (tail A z)⁻¹ = tail A z :=
  inv_eq_of_mul_eq_one_right (tail_sq A z)

theorem tail_conj (x : Up A) (z : Lamps H) :
    x * tail A z * x⁻¹ = tail A (shift x.h z) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Up.ext
  · simp [tail]
  · funext a
    simp [tail]
  · funext a
    simp [tail, shift, add_comm]

variable {A}

theorem base_sq {b : Up A} (hb : b.h = 1) : b*b = tail A ((b*b).z) := by
  apply Up.ext
  · simp [hb, tail]
  · funext a
    simp [hb, tail, twice]
  · rfl

theorem base_four {b : Up A} (hb : b.h = 1) : b^4 = 1 := by
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul, sq, sq, base_sq hb, tail_sq]

theorem up_exp (x : Up A) : x^16 = 1 := by
  have hi : A.π (x.h * x.h) = 1 := by
    apply Multiplicative.toAdd.injective
    change (A.π (x.h*x.h)).toAdd = 0
    rw [π_mul, direction_twice]
  have h : (x^4).h = 1 := by
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul, sq, sq, h_mul, h_mul, A.invol _ hi]
  rw [show (16:ℕ) = 4*4 by rfl, pow_mul, base_four h]

theorem base_diff (b a : Up A) (hb : b.h = 1) :
    (cmt b a).u = b.u + shift a.h b.u := by
  funext i
  simp only [cmt, u_mul, u_inv, h_mul, h_inv, hb, inv_one, one_mul, mul_one,
    mul_inv_cancel_left, Pi.add_apply, shift]
  rw [add_assoc, add_assoc, add_comm (b.u (a.h⁻¹ * i)), ← add_assoc (a.u i), twice, zero_add]

theorem conj_u (b a : Up A) (hb : b.h = 1) : (a*b*a⁻¹).u = shift a.h b.u := by
  funext i
  simp only [u_mul, u_inv, h_mul, hb, mul_one, mul_inv_cancel_left, shift]
  rw [add_comm, ← add_assoc, twice, zero_add]

theorem base_cmt (b c : Up A) (hb : b.h = 1) (hc : c.h = 1) :
    cmt b c = tail A (fun i => b.u i * c.u (i*A.d) + c.u i * b.u (i*A.d)) := by
  rw [cmt, mul_assoc (b*c), ← mul_inv_rev, mul_inv_eq_iff_eq_mul]
  apply Up.ext
  · simp [tail, hb, hc]
  · funext i
    simp [tail, hb, hc, add_comm]
  · funext i
    simp only [tail, z_mul, u_mul, hb, hc, inv_one, one_mul, Pi.zero_apply, zero_mul,
      add_zero]
    rw [add_assoc (b.u i * _), add_comm (c.z i + _) (c.u i * _),
      ← add_assoc (c.u i * _), twice, zero_add, add_comm (c.z i), add_comm (b.u i * _)]

theorem test_cmt (b a : Up A) (hb : b.h = 1) (ha : A.π a.h = 1) :
    cmt b (a*b*a⁻¹) = tail A (paired A (halfCross A b.u a.h)) := by
  have hh : (a*b*a⁻¹).h = 1 := by simp [hb]
  rw [base_cmt b _ hb hh, conj_u _ _ hb]
  congr 1
  funext i
  simp only [paired, halfCross, shift, inv_eq_of_mul_eq_one_right (A.invol _ ha),
    mul_assoc i A.d A.d, d_sq, mul_one, mul_comm]

end K544.Base
