import K1618.Defs
import K1618.PosScalar

/-! The induced action by positive scalars, written in output coordinates. -/
noncomputable section
namespace K1618.PosLift
open PosScalar

variable {Q A : Type} [Group Q] [AddCommGroup A]
  {S : Stage Q A} {D : Signed S} {m : ℕ} (U : Deep D m)

/-- Lift both integral functionals to the two distinguished units. -/
def chi (a : A) : B := ↑(X₀ ^ D.aug a) * (↑(Y₀ ^ U.d a) : B)

theorem chi_pos (a : A) : 0 < chi U a :=
  mul_pos (pos_zpow X₀ X₀_pos _) (pos_zpow Y₀ Y₀_pos _)

theorem chi_zero : chi U 0 = 1 := by simp [chi]

theorem chi_add (a b : A) : chi U (a + b) = chi U a * chi U b := by
  simp only [chi, map_add, zpow_add, Units.val_mul]
  ring

theorem chi_seed : chi U S.seed = ↑X₀ := by
  simp [chi, D.seed, U.dc]

theorem chi_deep : chi U U.a = ↑Y₀ := by
  simp [chi, U.aug_a, U.da]

theorem chi_spec (a : A) : p (chi U a) = (-1 : ℤ) ^ (D.aug a).natAbs := by
  let F := Units.map p.toMonoidHom
  have hx : F X₀ = -1 := Units.ext p_X₀
  have hy : F Y₀ = 1 := Units.ext p_Y₀
  rw [chi, map_mul]
  change (↑(F (X₀ ^ D.aug a)) : ℤ) * ↑(F (Y₀ ^ U.d a)) = _
  rw [map_zpow, map_zpow, hx, hy, one_zpow, Units.val_one, mul_one]
  simpa only [Int.cast_id, Int.negOnePow_def] using Int.coe_negOnePow ℤ (D.aug a)

/-- Scalar at output position x. -/
def wt (q x : Q) : B := chi U (S.act x⁻¹ (S.hd q))

theorem wt_pos (q x : Q) : 0 < wt U q x := chi_pos U _

theorem wt_spec (q x : Q) : p (wt U q x) = (-1 : ℤ) ^ (D.aug (S.hd q)).natAbs := by
  rw [wt, chi_spec, D.aug_act, Int.natAbs_mul, Int.natAbs_pow]
  simp

theorem wt_one (x : Q) : wt U 1 x = 1 := by
  have h : S.hd 1 = 0 := by simp [Stage.hd, S.coord_one]
  rw [wt, h, map_zero, chi_zero]

theorem wt_mul (q r x : Q) :
    wt U (q * r) x = wt U q x * wt U r ((S.drop q)⁻¹ * x) := by
  have h : S.hd (q*r) = S.hd q + S.act (S.drop q) (S.hd r) := S.mul_zero _ _
  simp only [wt, h, map_add, chi_add, mul_inv_rev, inv_inv, S.act_mul]

/-- Translation followed by the diagonal weight. -/
def move (q : Q) (b : Q →₀ B) : Q →₀ B :=
  let c := Finsupp.equivMapDomain (Equiv.mulLeft (S.drop q)) b
  Finsupp.onFinset c.support (fun x => wt U q x * c x) (by
    intro x hx
    exact Finsupp.mem_support_iff.mpr (fun h => hx (by rw [h, mul_zero])))

theorem move_apply (q : Q) (b : Q →₀ B) (x : Q) :
    move U q b x = wt U q x * b ((S.drop q)⁻¹ * x) := rfl

theorem move_add (q : Q) (a b : Q →₀ B) : move U q (a+b) = move U q a + move U q b := by
  ext x
  simp only [move_apply, Finsupp.add_apply, mul_add]

theorem move_one (b : Q →₀ B) : move U 1 b = b := by
  ext x
  simp [move_apply, wt_one]

theorem move_mul (q r : Q) (b : Q →₀ B) :
    move U (q * r) b = move U q (move U r b) := by
  ext x
  simp only [move_apply, wt_mul, map_mul, mul_inv_rev, mul_assoc]

def action (q : Q) : AddAut (Q →₀ B) where
  toFun := move U q
  invFun := move U q⁻¹
  left_inv b := by rw [← move_mul, inv_mul_cancel, move_one]
  right_inv b := by rw [← move_mul, mul_inv_cancel, move_one]
  map_add' := move_add U q

theorem action_apply (q : Q) (b : Q →₀ B) (x : Q) :
    action U q b x = wt U q x * b ((S.drop q)⁻¹ * x) := rfl

theorem action_single (q x : Q) (b : B) :
    action U q (Finsupp.single x b) =
      Finsupp.single (S.drop q * x) (wt U q (S.drop q * x) * b) := by
  ext y
  by_cases h : y = S.drop q * x
  · subst y
    simp [action_apply]
  · have h' : (S.drop q)⁻¹ * y ≠ x := by
      intro e
      exact h (by rw [← e, mul_inv_cancel_left])
    rw [action_apply, Finsupp.single_eq_of_ne h', mul_zero, Finsupp.single_eq_of_ne h]

theorem action_strict [LinearOrder Q] [MulLeftMono Q] (q : Q)
    {v w : Q →₀ B} (h : toColex v < toColex w) :
    toColex (action U q v) < toColex (action U q w) := by
  obtain ⟨i, he, hi⟩ := Finsupp.Colex.lt_iff.mp h
  refine Finsupp.Colex.lt_iff.mpr ⟨S.drop q * i, ?_, ?_⟩
  · intro j hj
    have hj' : i < (S.drop q)⁻¹ * j := by
      simpa using (mul_lt_mul_right hj (S.drop q)⁻¹)
    change action U q v j = action U q w j
    rw [action_apply, action_apply]
    exact congrArg _ (he _ hj')
  · change action U q v (S.drop q * i) < action U q w (S.drop q * i)
    rw [action_apply, action_apply, inv_mul_cancel_left]
    exact mul_lt_mul_of_pos_left hi (wt_pos U _ _)

end K1618.PosLift
