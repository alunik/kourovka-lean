import K20111.Order
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Algebra.Field.ZMod

/-! One affine chart of the blowup, with a tangent coordinate change for each letter. -/
noncomputable section
open MvPowerSeries
namespace K20111.Blowup

local notation "x" => (X false : R)
local notation "y" => (X true : R)

def chart (a : k) : V
  | false => x
  | true => x * (y + C a * x)

theorem chart_hs (a : k) : HasSubst (chart a) := by
  apply hasSubst_of_constantCoeff_zero
  intro i
  cases i <;> simp [chart]

/-- The transformed order-two error is divisible by the exceptional variable squared. -/
theorem chart_dvd (a : k) {f : R} (hf : O 2 f) : x^2 ∣ subst (chart a) f := by
  apply X_pow_dvd_iff.mpr
  intro e he
  rw [coeff_subst (chart_hs a), finsum_eq_zero_of_forall_eq_zero]
  intro d
  by_cases hd : d.degree < 2
  · have hz : coeff d f = 0 := coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) hf)
    rw [hz, zero_smul]
  let u : V := fun i => if i then y + C a * x else 1
  have hchart (i : Bool) : chart a i = x * u i := by
    cases i <;> simp [chart, u]
  have hp : x^2 ∣ d.prod (fun i n => chart a i ^ n) := by
    simp only [Finsupp.prod, hchart, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    exact dvd_mul_of_dvd_left (pow_dvd_pow x (show 2 ≤ d.degree from Nat.not_lt.mp hd)) _
  rw [X_pow_dvd_iff.mp hp e he, smul_zero]

/-- Tangency fixes the coefficient of the first variable. -/
theorem linear {v : V} (hv : Deep 2 (v - X)) (i : Bool) :
    coeff (Finsupp.single false 1) (v i) = coeff (Finsupp.single false 1) (X i : R) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply coeff_of_lt_order
  apply lt_of_lt_of_le _ (show O 2 (v i - X i) from hv i)
  simp

theorem first_ne_zero {h : V} (hh : Deep 2 (h - X)) : h false ≠ 0 := by
  intro h0
  have hl := linear hh false
  simp [h0] at hl

def Lifts (g : V) (a b : k) (h : V) : Prop :=
  ∀ i, subst h (chart b i) = subst (chart a) (g i)

theorem tangent_hs {h : V} (hh : Deep 2 (h - X)) : HasSubst h := by
  have hd := (hh.mono (show 1 ≤ 2 by decide)).add (show Deep 1 X from O.X)
  rw [sub_add_cancel] at hd
  exact hd.hs

theorem coords {g h : V} {a b : k} (hh : Deep 2 (h - X)) :
    Lifts g a b h ↔
    h false = subst (chart a) (g false) ∧
    h false * (h true + C b * h false) = subst (chart a) (g true) := by
  have hs := tangent_hs hh
  unfold Lifts
  rw [Bool.forall_bool]
  simp only [chart, ← coe_substAlgHom hs, map_add, map_mul, substAlgHom_X]
  simp [subst_C]

theorem lifts_unique {g h h' : V} {a b c : k} (hh : Deep 2 (h - X))
    (hh' : Deep 2 (h' - X)) (hb : Lifts g a b h) (hc : Lifts g a c h') :
    b = c ∧ h = h' := by
  obtain ⟨hx, hy⟩ := (coords hh).mp hb
  obtain ⟨hx', hy'⟩ := (coords hh').mp hc
  have he := hx.trans hx'.symm
  rw [← he] at hy'
  have hm := mul_left_cancel₀ (first_ne_zero hh) (hy.trans hy'.symm)
  have hbc := congrArg (coeff (Finsupp.single false 1)) hm
  simp only [map_add, coeff_C_mul, linear hh, linear hh', coeff_index_single_self_X,
    mul_one, add_right_inj] at hbc
  subst c
  exact ⟨rfl, funext fun i => by cases i; exact he; exact add_right_cancel hm⟩

theorem lifts_exist (g : V) (hg : Deep 2 (g - X)) (a : k) :
    ∃ (b : k) (h : V), Deep 2 (h - X) ∧ Lifts g a b h := by
  obtain ⟨F, hF⟩ := chart_dvd a (show O 2 (g false - x) from hg false)
  obtain ⟨J, hJ⟩ := chart_dvd a (show O 2 (g true - y) from hg true)
  have hs := chart_hs a
  simp only [← coe_substAlgHom hs, map_sub, substAlgHom_X] at hF hJ
  change substAlgHom hs (g false) - x = x^2 * F at hF
  change substAlgHom hs (g true) - x * (y + C a * x) = x^2 * J at hJ
  let t : R := C a + J
  let b := constantCoeff t
  let u := 1 + x * F
  have hunit : IsUnit u := isUnit_iff_constantCoeff.mpr (by simp [u])
  obtain ⟨z, hz⟩ := hunit.exists_right_inv
  have hcc : constantCoeff z = (1 : k) := by
    simpa [u] using congrArg constantCoeff hz
  let h : V := fun i => if i then z * (y + x * t) - C b * (x*u) else x*u
  have hu : O 2 (x*u - x) := by
    rw [show x*u - x = x*(x*F) by unfold u; ring]
    exact (O.X false).mul ((O.X false).mul_right F)
  have hh : Deep 2 (h - X) := by
    intro i
    cases i
    · exact hu
    · have hz' : O 1 (z - 1) := by simp [O, one_le_order_iff_constCoeff_eq_zero, hcc]
      have ht : O 1 (t - C b) := by simp [O, one_le_order_iff_constCoeff_eq_zero, b]
      change O 2 (z * (y + x * t) - C b * (x*u) - y)
      rw [show z * (y + x * t) - C b * (x*u) - y =
        (z - 1)*(y + x*t) + x*(t - C b) - C b*(x*u - x) by ring]
      exact ((hz'.mul ((O.X true).add ((O.X false).mul_right t))).add
        ((O.X false).mul ht)).sub (hu.mul_left (C b))
  refine ⟨b, h, hh, (coords hh).mpr ⟨?_, ?_⟩⟩
  · rw [← coe_substAlgHom hs]
    change x*u = substAlgHom hs (g false)
    rw [sub_eq_iff_eq_add.mp hF]
    unfold u
    ring
  · rw [← coe_substAlgHom hs]
    change x*u * (z * (y + x*t) - C b * (x*u) + C b * (x*u)) =
      substAlgHom hs (g true)
    rw [sub_add_cancel, mul_assoc, ← mul_assoc u z, hz, one_mul, sub_eq_iff_eq_add.mp hJ]
    unfold t
    ring

end K20111.Blowup
