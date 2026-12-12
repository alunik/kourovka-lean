import K1618.SignedStep
import K1618.SignedDeep
import K1618.SeqN
import K1618.SeqOrder
import K1618.Generate

/-! The induction step of the auxiliary tower, with a distinguished deep vector. -/
noncomputable section
namespace K1618

variable {Q A : Type} [Group Q] [AddCommGroup A] {S : Stage Q A}

namespace Signed
variable (D : Signed S)

theorem projection_hd (r : Seq D.step ℕ) :
    S.hd (Seq.tail D.step 0 r) = project S ((Seq.stage D.step).hd r) := by
  unfold Stage.hd
  rw [Seq.tail_apply]
  rfl

theorem lifted_apply (r : Seq D.step ℕ) (v : Q →₀ ℤ) :
    (Seq.stage D.step).act r v =
      ((-1 : ℤ) ^ (mass Q ((Seq.stage D.step).hd r)).natAbs) •
        translate (S.drop (Seq.tail D.step 0 r)) v := by
  change D.regular (Seq.tail D.step 0 r) v = _
  rw [regular_apply, sign, projection_hd, D.aug_project]

def lifted : Signed (Seq.stage D.step) where
  aug := mass Q
  seed := mass_single (1 : Q) 1
  aug_act r b := by
    rw [lifted_apply, map_zsmul, mass_translate, zsmul_eq_mul, Int.cast_id]
  base_act a b := by
    rw [lifted_apply, ← Seq.tail_drop, Stage.drop_base, map_one, translate_one, Stage.hd_base]

theorem generates (hg : S.Generates) : (Seq.stage D.step).Generates := by
  apply Stage.generates_of_span
  apply top_unique
  rw [← D.regular_span]
  apply AddSubgroup.closure_mono
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ (Subgroup.closure (Set.range (Seq.stage D.step).letter)).map
      (Seq.tail D.step (0 : ℕ)) := by rw [Seq.tail_map_closure D.step hg]; exact Subgroup.mem_top _
  obtain ⟨r, hr, hrx⟩ := hx
  refine ⟨⟨r, hr⟩, ?_⟩
  change D.step.act (Seq.tail D.step (0 : ℕ) r) D.step.v = _
  rw [hrx]

end Signed

theorem signed_step [LinearOrder Q] [MulLeftMono Q] (D : Signed S) (hg : S.Generates)
    (m : ℕ) (hm : 2 ≤ m) (hu : Subgroup.derivedSeries Q m = ⊥)
    (hl : Subgroup.derivedSeries Q (m-1) ≠ ⊥) :
    ∃ (R C : Type) (_ : Group R) (_ : AddCommGroup C) (_ : LinearOrder R) (_ : MulLeftMono R)
      (P : Stage R C) (D' : Signed P),
      P.Generates ∧ Subgroup.derivedSeries R (m+1) = ⊥ ∧ Nonempty (Deep D' (m+1)) := by
  let O : LinearOrder (Q →₀ ℤ) := Finsupp.Lex.linearOrder
  let T : @IsOrderedAddMonoid (Q →₀ ℤ) inferInstance O.toPreorder :=
    IsOrderedAddMonoid.of_addLeftMono (α := Lex (Q →₀ ℤ))
  refine ⟨Seq D.step ℕ, Q →₀ ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    Seq.stage D.step, D.lifted, D.generates hg, Seq.upper D.step ℕ hu, ?_⟩
  apply Signed.deep D.lifted rfl rfl (Seq.tail D.step (0 : ℕ))
    (Seq.tail_surjective D.step hg) _ m hm hl
  intro r b
  rw [Seq.stage_act, Seq.tail_up]
  exact D.regular_up _ _

end K1618
