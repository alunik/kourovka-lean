import K739.Relations

noncomputable section
open Equiv
namespace K739

/-- In any group satisfying the triangle relations, the fourth word at
`s = 1`, `t = 2` is a conjugate of `b`. -/
private theorem word_sq {G : Type} [Group G] (a b : G)
    (hb : b ^ 2 = 1) (hr : (a * b) ^ 3 = 1) :
    (a * b * a ^ 2 * b) ^ 2 = 1 := by
  let r := a * b
  have hi : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by rw [← sq, hb])
  have hr' : r ^ 2 = b * a⁻¹ := by
    calc
      _ = r⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hr)
      _ = _ := by rw [show r = a * b from rfl, mul_inv_rev, hi]
  have hw : a * b * a ^ 2 * b = (r * a) * b * (r * a)⁻¹ := by
    calc
      _ = r * a * r := by simp only [r, sq, mul_assoc]
      _ = r * a * (r ^ 2 * r⁻¹) := by rw [sq, mul_inv_cancel_right]
      _ = _ := by rw [hr', mul_inv_rev r a]; simp only [mul_assoc]
  rw [hw, conj_pow, hb, mul_one, mul_inv_cancel]

variable {X : Type}

/-- Realize the semidirect product action as affine permutations of arrays. -/
private def affinePerm (g : Perm X) (v : V X) : Perm (V X) where
  toFun z := v + act g z
  invFun z := act g⁻¹ (z - v)
  left_inv z := by simp [← act_mul]
  right_inv z := by simp [← act_mul]

private theorem affine_mul (g h : Perm X) (v w : V X) :
    affinePerm g v * affinePerm h w = affinePerm (g * h) (v + act g w) := by
  apply Equiv.ext
  intro z
  change v + act g (w + act h z) = (v + act g w) + act (g * h) z
  rw [act_add, act_mul, add_assoc]

private theorem affine_id : affinePerm (1 : Perm X) 0 = 1 := by
  apply Equiv.ext
  intro z
  change 0 + act 1 z = z
  rw [zero_add, act_one]

private theorem affine_sq (g : Perm X) (v : V X) :
    affinePerm g v ^ 2 = affinePerm (g ^ 2) (v + act g v) := by
  simp only [sq, affine_mul]

private theorem affine_at_zero (g : Perm X) (v : V X) : affinePerm g v 0 = v := by
  change v + act g 0 = v
  rw [act_zero, add_zero]

/-- At the parameter pair (1,2) the first two row families force the third. -/
theorem redundant (a b : Perm X) (hb : b ^ 2 = 1) (hr : (a * b) ^ 3 = 1)
    (y : V X) (h1 : y + act b y = 0)
    (h2 : act a y + act (a * b) (act a y) + act ((a * b) ^ 2) (act a y) = 0) :
    Rows a b 1 2 y := by
  have hb' : affinePerm b y ^ 2 = 1 := by
    rw [affine_sq, hb, h1, affine_id]
  have hr' : (affinePerm a 0 * affinePerm b y) ^ 3 = 1 := by
    rw [affine_mul, zero_add, pow_succ, affine_sq, affine_mul, h2, ← pow_succ, hr, affine_id]
  have hw := word_sq _ _ hb' hr'
  rw [affine_mul, zero_add, affine_sq, act_zero, add_zero, affine_mul, act_zero, add_zero,
    affine_mul, affine_sq] at hw
  refine ⟨h1, h2, ?_⟩
  simpa only [pow_one, affine_at_zero, Perm.one_apply] using DFunLike.congr_fun hw (0 : V X)

end K739
