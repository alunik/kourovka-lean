import K1618.SignedAct
import K1618.Stage

/-! A signed permutation step. The orbit of the seed contains every unit vector. -/
noncomputable section
namespace K1618.Signed

variable {Q A : Type} [Group Q] [AddCommGroup A] {S : Stage Q A}
variable (D : Signed S)

theorem regular_up (x : Q) (v : Q →₀ ℤ) :
    D.regular (S.up x) v = translate x v := by
  simp [regular_apply, sign]

theorem project_regular (q : Q) (v : Q →₀ ℤ) :
    project S (D.regular q v) = S.act q (project S v) := by
  rw [regular_apply, map_zsmul, project_translate]
  conv_rhs => rw [← S.split q, S.act_mul, D.base_act]
  rfl

def step : Step S (Q →₀ ℤ) where
  act := D.regular
  act_one := D.regular_one
  act_mul := D.regular_mul
  f := project S
  v := Finsupp.single 1 1
  fv := by rw [project_single, map_one, S.act_one, one_smul]
  equiv := D.project_regular

theorem regular_span :
    AddSubgroup.closure (Set.range fun q : Q => D.step.act q D.step.v) = ⊤ := by
  apply top_unique
  intro v hv0
  clear hv0
  induction v using Finsupp.induction_linear with
  | zero => exact AddSubgroup.zero_mem _
  | add _ _ ha hb => exact AddSubgroup.add_mem _ ha hb
  | single x z =>
    have h : D.step.act (S.up x) D.step.v = Finsupp.single x 1 := by
      change D.regular (S.up x) (Finsupp.single 1 1) = _
      rw [regular_up, translate_single, mul_one]
    have hx : Finsupp.single x (1 : ℤ) ∈
        AddSubgroup.closure (Set.range fun q : Q => D.step.act q D.step.v) :=
      AddSubgroup.subset_closure ⟨S.up x, h⟩
    simpa only [Finsupp.smul_single, zsmul_eq_mul, Int.cast_id, mul_one] using
      AddSubgroup.zsmul_mem _ hx z

end K1618.Signed
