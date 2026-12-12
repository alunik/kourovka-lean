import K914.RingTorsionDomain
import K914.RingTorsionPower
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Algebra.Group.Hom.End

/-! Torsion and nilpotence for the nonunital commutative rings arising in
the exact product charts. We adjoin an integral identity so that the
adjoint operation becomes ordinary multiplication on the translate by one. -/

set_option autoImplicit false

namespace K914

variable {R : Type*} [NonUnitalCommRing R] {A : Type*} [Group A]

local instance : IsScalarTower ℤ R R where
  smul_assoc n x y := (AddMonoidHom.mulRight y).map_zsmul n x

private lemma adjoint_pow_iff (φ : R → A) (hinj : Function.Injective φ)
    (hadj : ∀ x y, φ (x + y + x * y) = φ x * φ y) (x : R) (n : ℕ) :
    φ x ^ n = 1 ↔ (1 + (x : Unitization ℤ R)) ^ n = 1 := by
  have hzero : φ 0 = 1 := by
    have he := hadj 0 0
    simp only [zero_mul, add_zero] at he
    exact mul_left_cancel (he.symm.trans (mul_one _).symm)
  have hpow : ∃ y : R, 1 + (y : Unitization ℤ R) = (1 + (x : Unitization ℤ R)) ^ n ∧
      φ y = φ x ^ n := by
    induction n with
    | zero => exact ⟨0, by simp, by simp [hzero]⟩
    | succ n ih =>
      obtain ⟨y, hy, hφ⟩ := ih
      refine ⟨y + x + y * x, ?_, by rw [hadj, hφ, pow_succ]⟩
      rw [pow_succ, ← hy, Unitization.inr_add, Unitization.inr_add, Unitization.inr_mul]
      ring
  obtain ⟨y, hy, hφ⟩ := hpow
  constructor
  · intro h
    have hy0 := hinj ((hφ.trans h).trans hzero.symm)
    rw [← hy, hy0, Unitization.inr_zero, add_zero]
  · intro h
    have hy0 : (y : Unitization ℤ R) = 0 :=
      add_left_cancel ((hy.trans h).trans (add_zero _).symm)
    have he : y = 0 := Unitization.inr_injective (R := ℤ) hy0
    rw [← hφ, he, hzero]

private lemma unitization_mulLeft_pow (x y : R) (n : ℕ) :
    (↑(((AddMonoid.End.mulLeft x) ^ n) y) : Unitization ℤ R) =
      (x : Unitization ℤ R) ^ n * (y : Unitization ℤ R) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change (↑(x * (((AddMonoid.End.mulLeft x) ^ n) y)) : Unitization ℤ R) = _
    rw [Unitization.inr_mul, ih]
    exact (mul_assoc (x : Unitization ℤ R) ((x : Unitization ℤ R) ^ n) (y : Unitization ℤ R)).symm

/-- An injective adjoint representation with torsion image forces additive
torsion and nilpotent left multiplications. The additive order of an element
and the multiplicative order of its image have exactly the same prime divisors. -/
theorem adjoint_torsion (φ : R → A) (hinj : Function.Injective φ)
    (hadj : ∀ x y, φ (x + y + x * y) = φ x * φ y)
    (hfin : ∀ x, IsOfFinOrder (φ x)) (x : R) :
    IsOfFinAddOrder x ∧ (∃ n : ℕ, 0 < n ∧ ∀ y : R, ((AddMonoid.End.mulLeft x) ^ n) y = 0) ∧
      ∀ q : ℕ, q.Prime → (q ∣ orderOf (φ x) ↔ q ∣ addOrderOf x) := by
  have hpow := adjoint_pow_iff φ hinj hadj
  have hnil : IsNilpotent (x : Unitization ℤ R) := by
    let I : Ideal (Unitization ℤ R) :=
      { carrier := {y | y.fst = 0}
        zero_mem' := rfl
        add_mem' := by
          intro a b ha hb
          change a.fst = 0 at ha
          change b.fst = 0 at hb
          change (a + b).fst = 0
          rw [Unitization.fst_add, ha, hb, zero_add]
        smul_mem' := by
          intro a b hb
          change b.fst = 0 at hb
          change (a * b).fst = 0
          rw [Unitization.fst_mul, hb, mul_zero] }
    have hx : (x : Unitization ℤ R) ∈ I := Unitization.fst_inr ℤ x
    refine nilpotent_of_adjoint_ideal (S := Unitization ℤ R) (x := (x : Unitization ℤ R)) I ?_ hx
    intro y hy
    change y.fst = 0 at hy
    have he : (y.snd : Unitization ℤ R) = y := Unitization.ext hy.symm rfl
    rw [← he]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨_, (hfin y.snd).orderOf_pos,
      (hpow y.snd _).mp (pow_orderOf_eq_one _)⟩
  obtain ⟨N, hN⟩ := hnil
  have hm : (orderOf (φ x) ^ N) • x = 0 := by
    apply Unitization.inr_injective (R := ℤ)
    rw [Unitization.inr_smul, Unitization.inr_zero]
    exact nsmul_of_adjoint_power (x := (x : Unitization ℤ R)) (N := N)
      (m := orderOf (φ x)) hN ((hpow x _).mp (pow_orderOf_eq_one _))
  have hd : orderOf (φ x) ∣ addOrderOf x ^ N := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    apply (hpow x _).mpr
    refine adjoint_power_of_nsmul (x := (x : Unitization ℤ R)) (N := N)
      (m := addOrderOf x) hN ?_
    rw [← Unitization.inr_smul, addOrderOf_nsmul_eq_zero, Unitization.inr_zero]
  refine ⟨isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨_, pow_pos (hfin x).orderOf_pos _, hm⟩, ⟨N + 1, Nat.succ_pos _, ?_⟩, ?_⟩
  · intro y
    apply Unitization.inr_injective (R := ℤ)
    rw [unitization_mulLeft_pow, pow_succ, hN, zero_mul, zero_mul, Unitization.inr_zero]
  · intro q hq
    exact ⟨fun h => hq.dvd_of_dvd_pow (h.trans hd),
      fun h => hq.dvd_of_dvd_pow (h.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hm))⟩

end K914
