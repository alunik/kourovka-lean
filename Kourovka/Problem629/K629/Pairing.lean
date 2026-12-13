import K629.Core

set_option autoImplicit false
noncomputable section
namespace K629
universe u
variable {H : Type u} [Group H]

/-- A section of the translations. No multiplicativity is assumed. -/
structure Lift (f : MulAut H ≃* A) where
  x : V → H
  px : ∀ v, piH f (x v) = tr v

variable {f : MulAut H ≃* A}

theorem central_of_pi {a : H} (h : piH f a = 1) (x : H) : Commute a x :=
  ((Subgroup.mem_center_iff.mp ((pker f a).mp h)) x).symm

theorem br_shift {x y z w : H} (hz : piH f z = 1) (hw : piH f w = 1) :
    (z*x)*(w*y)*((w*y)*(z*x))⁻¹ = x*y*(y*x)⁻¹ := by
  calc
    _ = (z*w)*(x*y)*((z*w)*(y*x))⁻¹ := by
      rw [show z*x*(w*y) = z*w*(x*y) by
            rw [mul_assoc, ← mul_assoc x, ← (central_of_pi hw x).eq]; simp [mul_assoc],
          show w*y*(z*x) = z*w*(y*x) by
            rw [← mul_assoc, ← (central_of_pi hz (w*y)).eq]; simp [mul_assoc]]
    _ = _ := by
      have hz' : piH f (z*w) = 1 := by rw [map_mul,hz,hw,one_mul]
      rw [mul_inv_rev, ← mul_assoc, mul_assoc (z*w), (central_of_pi hz' (x*y*(y*x)⁻¹)).eq,
          mul_inv_cancel_right]

namespace Lift
variable (s : Lift f)

def k (v u : V) := s.x v * s.x u * (s.x u * s.x v)⁻¹

theorem pk (v u : V) : piH f (s.k v u) = 1 := by
  simp only [k, map_mul, map_inv, s.px, ← tr_add, add_comm u v, mul_inv_cancel]

theorem krep {v u : V} {a b : H} (ha : piH f a = tr v) (hb : piH f b = tr u) :
    a*b*(b*a)⁻¹ = s.k v u := by
  have h := br_shift (x := s.x v) (y := s.x u) (f := f)
    (z := a * (s.x v)⁻¹) (w := b * (s.x u)⁻¹)
    (by rw [map_mul,map_inv,ha,s.px,mul_inv_cancel])
    (by rw [map_mul,map_inv,hb,s.px,mul_inv_cancel])
  simpa only [k, inv_mul_cancel_right] using h

theorem flip (v u : V) : s.k v u = (s.k u v)⁻¹ := by simp [k,mul_assoc]
theorem diag (v : V) : s.k v v = 1 := by simp [k]
theorem kadd (a b u : V) : s.k (a+b) u = s.k a u * s.k b u := by
  rw [← s.krep (a := s.x a * s.x b) (by rw [map_mul,s.px,s.px,tr_add]) (s.px u)]
  have h := (central_of_pi (s.pk b u) (s.x a)).eq
  have h' := (central_of_pi (s.pk b u) (s.k a u)).eq
  rw [← h', ← show s.x a * s.k b u * (s.x a)⁻¹ = s.k b u by rw [← h,mul_inv_cancel_right]]
  unfold k
  group

theorem kadd2 (a b u : V) : s.k u (a+b) = s.k u a * s.k u b := by
  rw [add_comm, s.flip u, s.kadd, mul_inv_rev, ← s.flip u, ← s.flip u]

theorem kn (n : ℕ) (v u : V) : s.k (n • v) u = s.k v u ^ n := by
  induction n with
  | zero =>
    rw [zero_smul, pow_zero]
    have h := s.kadd 0 0 u
    rw [zero_add] at h
    exact (mul_left_cancel ((mul_one _).trans h)).symm
  | succ n ih => rw [succ_nsmul, s.kadd, ih, pow_succ]

theorem kn2 (n : ℕ) (v u : V) : s.k u (n • v) = s.k u v ^ n := by
  rw [s.flip u, s.kn, s.flip u v, inv_pow]

theorem kseven (v u : V) : s.k v u ^ 7 = 1 := by
  have h : (7:ℕ) • v = 0 := by ext <;> simp [nsmul_eq_mul, show (7 : F) = 0 by decide]
  rw [← s.kn, h, ← zero_smul ℕ v, s.kn, pow_zero]

theorem kmember (v u : V) : ∃ n : ℤ, s.k v u = s.k e1 e2 ^ n := by
  have exp (a : V) : a = a.1.val • e1 + a.2.val • e2 := by
    ext <;> simp [e1,e2,nsmul_eq_mul]
  refine ⟨(v.1.val : ℤ) * u.2.val - (v.2.val : ℤ) * u.1.val, ?_⟩
  conv_lhs => rw [exp v, exp u]
  rw [s.kadd, s.kn, s.kn, s.kadd2, s.kadd2, s.kn2, s.kn2, s.kn2, s.kn2, s.diag,
      s.diag, s.flip e2 e1]
  simp only [one_pow,one_mul,mul_one,inv_pow,← pow_mul,zpow_sub,← Nat.cast_mul,
    zpow_natCast,Nat.mul_comm u.2.val,Nat.mul_comm u.1.val]

end Lift
end K629
