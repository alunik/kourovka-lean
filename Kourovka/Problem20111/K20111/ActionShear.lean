import K20111.ActionChart
import K20111.Core

noncomputable section
open MvPowerSeries
namespace K20111.Blowup
local notation "x" => (X false : R)
local notation "y" => (X true : R)

def shift (f : R) (hf : O 2 f) : G := make (vec true f) (deep_vec true hf)

@[simp] theorem shift_x (f : R) (hf : O 2 f) : shift f hf false = x := by
  simp [shift, make, vec]

@[simp] theorem shift_y (f : R) (hf : O 2 f) : shift f hf true = y + f := by
  simp [shift, make, vec]

theorem xpow (n : ℕ) : O (n+2) (x^(n+2)) := by
  simpa only [one_mul] using (O.X false).pow (n+2)

def shear (n : ℕ) := shift (x^(n+2)) ((xpow n).mono (by omega))

@[simp] theorem shear_x (n : ℕ) : shear n false = x := shift_x ..
@[simp] theorem shear_y (n : ℕ) : shear n true = y + x^(n+2) := shift_y ..

theorem shear_level (n : ℕ) : level (n+2) (shear n) := by
  unfold level shear shift
  rw [disp_make]
  exact deep_vec _ (xpow n)

/-- The substitution by a product is pullback first by the left factor. -/
theorem Lifts.mul {g h u v : G} {a b c : k}
    (hu : Lifts g.val b c u.val) (hv : Lifts h.val a b v.val) :
    Lifts (g*h).val a c (u*v).val := by
  intro i
  calc
    _ = subst v.val (subst u.val (chart c i)) :=
      (subst_comp_subst_apply u.hasSubst v.hasSubst _).symm
    _ = subst v.val (subst (chart b) (g i)) := by rw [hu i]
    _ = subst (fun j => subst v.val (chart b j)) (g i) :=
      subst_comp_subst_apply (chart_hs b) v.hasSubst _
    _ = subst (fun j => subst (chart a) (h j)) (g i) := by rw [funext hv]
    _ = subst (chart a) ((g*h) i) :=
      (subst_comp_subst_apply h.hasSubst (chart_hs a) _).symm

theorem lift_one (a : k) : Lifts (1:G).val a a (1:G).val := by
  intro i
  change subst (X : V) (chart a i) = subst (chart a) (X i : R)
  rw [subst_self, subst_X (chart_hs a)]
  rfl

theorem lift_shift (a c : k) :
    Lifts (shift (C c*x^2) (((O.X false).pow 2).mul_left (C c))).val a (a+c) (1:G).val := by
  refine (coords (1:G).tangent).mpr ⟨?_, ?_⟩
  · rw [G.one_apply, shift_x, subst_X (chart_hs a)]
    rfl
  · rw [G.one_apply, G.one_apply, shift_y, subst_add (chart_hs a), subst_X (chart_hs a),
      subst_mul (chart_hs a), subst_C, subst_pow (chart_hs a), subst_X (chart_hs a),
      map_add, chart, chart]
    ring

theorem lift_shear (n : ℕ) : Lifts (shear (n+1)).val 0 0 (shear n).val := by
  refine (coords (shear n).tangent).mpr ⟨?_, ?_⟩
  · rw [shear_x, shear_x, subst_X (chart_hs 0)]
    rfl
  · simp only [shear_x, shear_y, map_zero, zero_mul, add_zero, subst_add (chart_hs 0),
      subst_X (chart_hs 0), subst_pow (chart_hs 0), chart]
    rw [show n+1+2 = n+2+1 by omega, pow_succ x (n+2), mul_add, mul_comm x (x^(n+2))]

end K20111.Blowup
