import K20111.ActionCentralizer
import K20111.ActionShear
import K20111.Basic
import Mathlib.Data.Fintype.BigOperators

/-! A finite product over translations separates two centralizers. -/
noncomputable section
open MvPowerSeries
namespace K20111
namespace Blowup

local notation "x" => (X false : R)
local notation "y" => (X true : R)

variable (s : Finset ℕ)

def comb (v : s → k) : R := ∑ i : s, C (v i) * x^(i.val+2)

def orbitProd (z : R) : R := ∏ v : s → k, (z + comb s v)

theorem comb_add (u v : s → k) : comb s (u+v) = comb s u + comb s v := by
  simp only [comb, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem comb_single (i : s) : comb s (Pi.single i 1) = x^(i.val+2) := by
  unfold comb
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

theorem orbit_invariant {n : ℕ} (hn : n ∈ s) :
    orbitProd s (y + x^(n+2)) = orbitProd s y := by
  let u : s → k := Pi.single ⟨n, hn⟩ 1
  have hu : comb s u = x^(n+2) := comb_single s ⟨n, hn⟩
  unfold orbitProd
  apply Fintype.prod_equiv (Equiv.addLeft u)
  intro w
  change y + x^(n+2) + comb s w = y + comb s (u+w)
  rw [comb_add, hu, add_assoc]

theorem orbit_subst {v : V} (hv : HasSubst v) (hx : v false = x) (z : R) :
    subst v (orbitProd s z) = orbitProd s (subst v z) := by
  have hC (c : k) : substAlgHom hv (C c : R) = C c := by
    rw [substAlgHom_apply, subst_C]
  simp only [← coe_substAlgHom hv, orbitProd, comb, map_prod, map_add, map_sum, map_mul,
    hC, map_pow, substAlgHom_X, hx]

theorem orbit_zero : orbitProd s 0 = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ (0 : s → k))
  simp [comb]

theorem orbit_ne {n : ℕ} (hn : n ∉ s) : orbitProd s (x^(n+2)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro w _
  let d := Finsupp.single false (n+2)
  have h : coeff d (comb s w) = 0 := by
    rw [comb, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : d ≠ Finsupp.single false (i.val + 2) := by
      intro h
      have he := congrArg (fun a : Bool →₀ ℕ => a false) h
      have hni : n = i.val := by simpa [d] using he
      exact hn (hni ▸ i.property)
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne, mul_zero]
  intro H
  have h' := congrArg (coeff d) H
  rw [map_add, h, coeff_X_pow, ite_eq_left rfl, add_zero, map_zero] at h'
  exact one_ne_zero h'

theorem orbit_moved {n : ℕ} (hn : n ∉ s) :
    orbitProd s (y + x^(n+2)) ≠ orbitProd s y := by
  let v : V := fun i => if i then 0 else x
  have hv : HasSubst v := hasSubst_of_constantCoeff_zero fun i => by cases i <;> simp [v]
  have hx : v false = x := rfl
  intro h
  have h' := congrArg (subst v : R → R) h
  rw [orbit_subst s hv hx, orbit_subst s hv hx, subst_add hv, subst_X hv,
    subst_pow hv, subst_X hv, hx, show v true = 0 from rfl, zero_add, orbit_zero] at h'
  exact orbit_ne s hn h'

def detector : G := shift (x^2 * orbitProd s y) (((O.X false).pow 2).mul_right _)

theorem tests_iff (n : ℕ) :
    shear n * detector s = detector s * shear n ↔
    orbitProd s (y + x^(n+2)) = orbitProd s y := by
  have hright : (detector s * shear n) true = y + x^(n+2) + x^2 * orbitProd s (y + x^(n+2)) := by
    rw [G.mul_apply, detector, shift_y, subst_add (shear n).hasSubst,
      subst_X (shear n).hasSubst, subst_mul (shear n).hasSubst,
      subst_pow (shear n).hasSubst, subst_X (shear n).hasSubst,
      orbit_subst s (shear n).hasSubst (shear_x n), subst_X (shear n).hasSubst,
      shear_y, shear_x]
  have hleft : (shear n * detector s) true = y + x^(n+2) + x^2 * orbitProd s y := by
    rw [G.mul_apply, shear_y, subst_add (detector s).hasSubst, subst_X (detector s).hasSubst,
      subst_pow (detector s).hasSubst, subst_X (detector s).hasSubst, detector,
      shift_x, shift_y, add_right_comm]
  constructor
  · intro h
    have hx : x ≠ 0 := first_ne_zero (1:G).tangent
    rw [h, hright] at hleft
    exact mul_left_cancel₀ (pow_ne_zero _ hx) (add_left_cancel hleft)
  · intro h
    apply G.ext_apply
    intro i
    cases i
    · simp only [G.mul_apply, detector, shift_x, shear_x, subst_X (shear n).hasSubst,
        subst_X (shift _ _).hasSubst]
    · rw [hright, hleft, h]

end Blowup
open Blowup

universe u

theorem nonlinear : Nonlinear.{u} G := by
  apply nonlinear_of_tests shear
  intro s
  obtain ⟨n,hn⟩ := s.exists_notMem
  exact ⟨detector s,n, fun i hi => (tests_iff s i).mpr (orbit_invariant s hi),
    fun h => orbit_moved s hn ((tests_iff s n).mp h)⟩

end K20111
