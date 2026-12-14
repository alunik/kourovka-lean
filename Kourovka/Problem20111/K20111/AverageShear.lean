import K20111.AverageTranslations
import K20111.Basic

noncomputable section
namespace K20111.Average
open MvPowerSeries Finset
variable {m l : ℕ}

def shear (i : Bool) (hm : 2 ≤ m) (u : Idx l) : G :=
  make (vec (!i) (step i m u)) (deep_vec _ ((step_deep _ _ _).mono hm))

lemma shear_i (i : Bool) (hm : 2 ≤ m) (u : Idx l) : shear i hm u i = X i := by
  cases i <;> simp [shear, make, vec]

lemma shear_j (i : Bool) (hm : 2 ≤ m) (u : Idx l) :
    shear i hm u (!i) = node i m u := by
  simp [shear, make, vec, node]

def avg (i : Bool) (hm : 2 ≤ m) (l : ℕ) : R →+ R where
  toFun f := ∑ u : Idx l, subst (shear i hm u).val f
  map_zero' := by
    apply Finset.sum_eq_zero
    intro u _
    rw [← coe_substAlgHom (shear i hm u).hasSubst, map_zero]
  map_add' f g := by
    simp only [subst_add (shear i hm _).hasSubst, Finset.sum_add_distrib]

end K20111.Average
