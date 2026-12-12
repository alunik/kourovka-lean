import K1618.SignedVec
import K1618.Defs

/-! The signed action and the equivariant projection to the preceding layer. -/
noncomputable section
namespace K1618

variable {Q A : Type} [Group Q] [AddCommGroup A] {S : Stage Q A}

namespace Signed

theorem parity_add (i j : ℤ) :
    (-1 : ℤ) ^ (i+j).natAbs = (-1 : ℤ) ^ i.natAbs * (-1 : ℤ) ^ j.natAbs := by
  rw [← pow_add]
  apply neg_one_pow_congr
  simp only [Nat.even_iff]
  omega

def negateIfOdd (i : ℤ) (M : Type) [AddCommGroup M] : AddAut M where
  toFun v := ((-1 : ℤ) ^ i.natAbs) • v
  invFun v := ((-1 : ℤ) ^ i.natAbs) • v
  left_inv v := by simp only [← mul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  right_inv v := by simp only [← mul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  map_add' _ _ := smul_add _ _ _

variable (D : Signed S)

def sign (q : Q) : ℤ := (-1 : ℤ) ^ (D.aug (S.hd q)).natAbs

theorem sign_one : D.sign 1 = 1 := by
  simp [sign, Stage.hd, S.coord_one]

theorem sign_mul (q r : Q) : D.sign (q*r) = D.sign q * D.sign r := by
  unfold sign Stage.hd
  rw [S.mul_zero, map_add, parity_add, D.aug_act, Int.natAbs_mul, Int.natAbs_pow]
  simp

def regular (q : Q) : AddAut (Q →₀ ℤ) :=
  (translate (S.drop q)).trans (negateIfOdd (D.aug (S.hd q)) _)

theorem regular_apply (q : Q) (v : Q →₀ ℤ) :
    D.regular q v = D.sign q • translate (S.drop q) v := rfl

theorem regular_one (v : Q →₀ ℤ) : D.regular 1 v = v := by
  rw [regular_apply, sign_one, map_one, translate_one, one_smul]

theorem regular_mul (q r : Q) (v : Q →₀ ℤ) :
    D.regular (q*r) v = D.regular q (D.regular r v) := by
  rw [regular_apply, sign_mul, map_mul, translate_mul, mul_smul, regular_apply, regular_apply,
    map_zsmul]

def project (S : Stage Q A) : (Q →₀ ℤ) →+ A :=
  Finsupp.liftAddHom (fun x => zmultiplesHom A (S.act (S.up x) S.seed))

theorem project_single (x : Q) (z : ℤ) :
    project S (Finsupp.single x z) = z • S.act (S.up x) S.seed :=
  Finsupp.liftAddHom_apply_single (fun x => zmultiplesHom A (S.act (S.up x) S.seed)) x z

theorem project_translate (x : Q) (v : Q →₀ ℤ) :
    project S (translate x v) = S.act (S.up x) (project S v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | single y z =>
    rw [translate_single, project_single, project_single, map_mul, S.act_mul, map_zsmul]
  | add v w hv hw => rw [map_add, map_add, map_add, map_add, hv, hw]

theorem aug_project (v : Q →₀ ℤ) : D.aug (project S v) = mass Q v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | single y z =>
    rw [project_single, map_zsmul, D.aug_act, D.seed, mass_single]
    simp [Stage.hd, S.up_zero]
  | add v w hv hw => rw [map_add, map_add, map_add, hv, hw]

end Signed
end K1618
