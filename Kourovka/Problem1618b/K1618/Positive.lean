import K1618.PosAction
import K1618.Stage

/-!
Specialize the weighted representation to the signed stage. On the summand
at the identity the two prescribed group elements act by X and 2+X.
-/
noncomputable section
namespace K1618
namespace PosLift
open PosScalar

variable {Q A : Type} [Group Q] [AddCommGroup A]
  {S : Stage Q A} {D : Signed S} {m : ℕ} (U : Deep D m)

def proj (T : Stage Q A) : (Q →₀ B) →+ A :=
  Finsupp.liftAddHom fun x =>
    { toFun := fun b => p b • T.act (T.up x) T.seed
      map_zero' := by simp
      map_add' := by intros; rw [map_add, add_smul] }

theorem proj_single (x : Q) (b : B) :
    proj S (Finsupp.single x b) = p b • S.act (S.up x) S.seed := by
  rw [proj, Finsupp.liftAddHom_apply_single]
  rfl

theorem proj_equiv (q : Q) (v : Q →₀ B) :
    proj S (action U q v) = S.act q (proj S v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | single x b =>
    have h : S.act q (S.act (S.up x) S.seed) =
        ((-1 : ℤ) ^ (D.aug (S.hd q)).natAbs) •
          S.act (S.up (S.drop q * x)) S.seed := by
      calc
        _ = S.act (S.base (S.hd q) * S.up (S.drop q)) (S.act (S.up x) S.seed) := by
          rw [S.split]
        _ = _ := by rw [S.act_mul, D.base_act, ← S.act_mul, ← map_mul]
    rw [action_single, proj_single, proj_single, map_mul, wt_spec, map_zsmul, h,
      mul_comm _ (p b), mul_smul]

def step : Step S (Q →₀ B) where
  act := action U
  act_one := move_one U
  act_mul := move_mul U
  f := proj S
  v := Finsupp.single 1 1
  fv := by rw [proj_single, map_one, map_one, S.act_one, one_smul]
  equiv := proj_equiv U

theorem act_base (a : A) (b : B) :
    action U (S.base a) (Finsupp.single 1 b) = Finsupp.single 1 (chi U a * b) := by
  rw [action_single, S.drop_base, one_mul, wt, inv_one, S.hd_base, S.act_one]

theorem iter_single (r : ℕ) :
    ∃ b : B, ((fun x => x + action U (S.base S.seed) x)^[r]) (Finsupp.single 1 1) =
      Finsupp.single 1 b := by
  induction r with
  | zero => exact ⟨1, rfl⟩
  | succ r ih =>
    obtain ⟨b, hb⟩ := ih
    rw [Function.iterate_succ_apply', hb]
    exact ⟨b + chi U S.seed * b, by rw [act_base, Finsupp.single_add]⟩

theorem deformation (r : ℕ) :
    let b := ((fun x => x + action U (S.base S.seed) x)^[r]) (Finsupp.single 1 1)
    action U (S.base U.a) b = b + b + action U (S.base S.seed) b := by
  obtain ⟨b, hb⟩ := iter_single U r
  dsimp only
  rw [hb, act_base, act_base, chi_deep, chi_seed, Y₀_eq, add_mul, two_mul,
    Finsupp.single_add, Finsupp.single_add]

theorem isPositive [LinearOrder Q] [MulLeftMono Q] :
    Positive U (show Step S (Colex (Q →₀ B)) from step U) where
  mono q _ _ h := action_strict U q h
  nonzero := by
    change (Finsupp.single (1 : Q) (1 : B)) ≠ 0
    exact fun h => one_ne_zero (Finsupp.single_eq_zero.mp h)
  neg := by rw [D.base_act, D.seed]; simp
  deform := deformation U

end PosLift

theorem positive_step {Q A : Type} [Group Q] [AddCommGroup A] [LinearOrder Q] [MulLeftMono Q]
    {S : Stage Q A} {D : Signed S} {m : ℕ} (U : Deep D m) :
    ∃ (B : Type) (_ : AddCommGroup B) (_ : LinearOrder B) (_ : IsOrderedAddMonoid B)
      (E : Step S B), Positive U E :=
  ⟨Colex (Q →₀ PosScalar.B), inferInstance, inferInstance, inferInstance,
    PosLift.step U, PosLift.isPositive U⟩

end K1618
