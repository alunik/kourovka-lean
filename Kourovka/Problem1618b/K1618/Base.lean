import K1618.SeqN
import K1618.SeqOrder
import K1618.SignedAct
import K1618.Generate

/-!
The base of the signed tower. The auxiliary sequence group over ℤ/2 is
abelian. Lifting its entries to integers, the next entry determines the
sign in the multiplication law.
-/
noncomputable section
namespace K1618
namespace BaseTwo
open scoped commutatorElement

private def trivial : Stage Unit Unit where
  coord := ⟨fun _ => 0, fun _ => 1, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  drop := MonoidHom.id _
  up := MonoidHom.id _
  act _ := AddEquiv.refl _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  seed := 0
  coord_one := rfl
  drop_apply _ _ := rfl
  up_zero _ := rfl
  up_succ _ _ := rfl
  mul_zero _ _ := Subsingleton.elim _ _

private def modStep : Step trivial (ZMod 2) where
  act _ := AddEquiv.refl _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  f := 0
  v := 1
  fv := rfl
  equiv _ _ := Subsingleton.elim _ _

private abbrev Q₁ := Seq modStep ℕ
private def S₁ : Stage Q₁ (ZMod 2) := Seq.stage modStep

private theorem hd_add (q r : Q₁) : S₁.hd (q*r) = S₁.hd q + S₁.hd r :=
  S₁.hd_mul q r

private def flip (a : ZMod 2) : AddAut ℤ := Signed.negateIfOdd a.val ℤ

private theorem flip_val (a : ZMod 2) (b : ℤ) :
    flip a b = (-1 : ℤ)^a.val * b := by
  change ((-1 : ℤ)^(a.val : ℤ).natAbs) • b = _
  rw [Int.natAbs_natCast, zsmul_eq_mul, Int.cast_id]

private theorem flip_cast (z b : ℤ) :
    flip (z : ZMod 2) b = (-1 : ℤ)^z.natAbs * b := by
  rw [flip_val]
  congr 1
  apply neg_one_pow_congr
  rw [← ZMod.natCast_eq_zero_iff_even, ZMod.natCast_zmod_val,
    ZMod.intCast_eq_zero_iff_even, Int.natAbs_even]

private theorem flip_add (a b : ZMod 2) (c : ℤ) :
    flip (a+b) c = flip a (flip b c) := by
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective b
  rw [← Int.cast_add, flip_cast, flip_cast, flip_cast, Signed.parity_add, mul_assoc]

private def liftStep : Step S₁ ℤ where
  act q := flip (S₁.hd q)
  act_one a := by rw [S₁.hd_one, flip_val]; simp
  act_mul q r a := by rw [hd_add, flip_add]
  f := (Int.castRingHom (ZMod 2)).toAddMonoidHom
  v := 1
  fv := by change ((1 : ℤ) : ZMod 2) = 1; rw [Int.cast_one]
  equiv q b := by
    change ((flip (S₁.hd q) b : ℤ) : ZMod 2) = (b : ZMod 2)
    rw [flip_val, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      ZMod.neg_eq_self_mod_two, one_pow, one_mul]

private abbrev Q₂ := Seq liftStep ℕ
private def S₂ : Stage Q₂ ℤ := Seq.stage liftStep

private theorem act_val (q : Q₂) (b : ℤ) :
    S₂.act q b = (-1 : ℤ)^(S₂.hd q).natAbs * b := by
  change flip (S₁.hd (Seq.tail liftStep (0 : ℕ) q)) b = _
  have h : S₁.hd (Seq.tail liftStep (0 : ℕ) q) = (S₂.hd q : ZMod 2) := by
    rw [Stage.hd, Seq.tail_apply]
    rfl
  rw [h, flip_cast]

private def signed : Signed S₂ where
  aug := AddMonoidHom.id ℤ
  seed := rfl
  aug_act := act_val
  base_act a b := by
    change S₂.act (S₂.base a) b = ((-1 : ℤ)^a.natAbs) • b
    rw [act_val, S₂.hd_base, zsmul_eq_mul, Int.cast_id]

private theorem generates : S₂.Generates := by
  apply S₂.generates_of_span
  apply top_unique
  intro z _
  have h : (1 : ℤ) ∈ AddSubgroup.closure
      (Set.range fun q : ↥(Subgroup.closure (Set.range S₂.letter)) => S₂.act q.val S₂.seed) :=
    AddSubgroup.subset_closure ⟨1, S₂.act_one S₂.seed⟩
  simpa only [zsmul_eq_mul, Int.cast_id, mul_one] using AddSubgroup.zsmul_mem _ h z

private theorem upper : Subgroup.derivedSeries Q₂ 2 = ⊥ := by
  apply Seq.upper liftStep ℕ (m := 1)
  apply Seq.upper modStep ℕ (m := 0)
  apply bot_unique
  intro x _
  rw [Subgroup.mem_bot]

private theorem lower : Subgroup.derivedSeries Q₂ (2-1) ≠ ⊥ := by
  intro h
  let x := S₂.base 1
  have hcomm : ⁅S₂.up x, x⁆ ∈ Subgroup.derivedSeries Q₂ 1 :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [h, Subgroup.mem_bot] at hcomm
  change S₂.up x * S₂.base 1 * (S₂.up x)⁻¹ * (S₂.base 1)⁻¹ = 1 at hcomm
  rw [S₂.up_base_conj, act_val, show S₂.hd x = 1 from S₂.hd_base _,
    ← S₂.base_neg, ← S₂.base_add] at hcomm
  have hz := congrArg S₂.hd hcomm
  rw [S₂.hd_base, S₂.hd_one] at hz
  norm_num at hz

end BaseTwo

theorem base_two :
    ∃ (Q A : Type) (_ : Group Q) (_ : AddCommGroup A) (_ : LinearOrder Q) (_ : MulLeftMono Q)
      (S : Stage Q A) (_ : Signed S), S.Generates ∧ Subgroup.derivedSeries Q 2 = ⊥ ∧
      Subgroup.derivedSeries Q (2-1) ≠ ⊥ :=
  ⟨BaseTwo.Q₂, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    BaseTwo.S₂, BaseTwo.signed, BaseTwo.generates, BaseTwo.upper, BaseTwo.lower⟩

end K1618
