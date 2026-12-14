import K1417.Base
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Set.Countable

/-! Explicit transvections in the kernel and countability via basis images. -/

namespace K1417
open scoped commutatorElement

private def appendToX {n : ℕ} (r : F n) : F n →* F n :=
  FreeGroup.lift fun i => if i.val = 0 then FreeGroup.of i * r else FreeGroup.of i

private theorem appendToX_of {n : ℕ} (r : F n) (i : Fin (n+3)) :
    appendToX r (FreeGroup.of i) =
      if i.val = 0 then FreeGroup.of i * r else FreeGroup.of i :=
  FreeGroup.lift_apply_of

private theorem appendToX_tail {n : ℕ} (r : F n) (m : ℕ) :
    appendToX r (tailWord n m) = tailWord n m := by
  simp [tailWord, u, map_commutatorElement, Y, Z, appendToX_of]

private theorem appendToX_undo {n : ℕ} {r s : F n}
    (h : appendToX s r = s⁻¹) : Function.LeftInverse (appendToX s) (appendToX r) := by
  have he : (appendToX s).comp (appendToX r) = MonoidHom.id (F n) := by
    apply FreeGroup.ext_hom
    intro i
    by_cases hi : i.val = 0 <;> simp [appendToX_of, hi, h]
  exact fun w => DFunLike.congr_fun he w

private def twistX (n m : ℕ) : MulAut (F n) where
  toFun := appendToX (tailWord n m)
  invFun := appendToX (tailWord n m)⁻¹
  left_inv := appendToX_undo (by rw [appendToX_tail, inv_inv])
  right_inv := appendToX_undo (by rw [map_inv, appendToX_tail])
  map_mul' := map_mul _

private theorem tail_mem (n m : ℕ) : tailWord n m ∈ Subgroup.derivedSeries (F n) 2 := by
  have hu (d : ℕ) : u n d ∈ Subgroup.derivedSeries (F n) 1 := by
    change ⁅Y n ^ d, Z n⁆ ∈ Subgroup.derivedSeries (F n) 1
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [Subgroup.derivedSeries_succ]
  exact Subgroup.commutator_mem_commutator (hu 1) (hu (m+2))

/-- Append the specified double commutator to x and fix all other letters. -/
def transvection (n m : ℕ) : K n := by
  refine ⟨twistX n m, ?_⟩
  let q := QuotientGroup.mk' (Subgroup.derivedSeries (F n) 2)
  have ht : q (tailWord n m) = 1 := (QuotientGroup.eq_one_iff _).mpr (tail_mem n m)
  have he : q.comp (appendToX (tailWord n m)) = q := by
    apply FreeGroup.ext_hom
    intro i
    by_cases hi : i.val = 0 <;> simp only [MonoidHom.comp_apply, appendToX_of, hi,
      ite_true, ite_false, map_mul, ht, mul_one]
  intro w
  exact QuotientGroup.eq.mp (DFunLike.congr_fun he.symm w)

theorem transvection_X (n m : ℕ) :
    (transvection n m).val (X n) = X n * tailWord n m := by
  change appendToX (tailWord n m) (X n) = _
  simp [X, appendToX_of]

theorem transvection_fixed (n m : ℕ) (i : Fin (n+3)) (hi : i.val ≠ 0) :
    (transvection n m).val (FreeGroup.of i) = FreeGroup.of i := by
  change appendToX (tailWord n m) (FreeGroup.of i) = _
  rw [appendToX_of, ite_eq_right hi]

theorem K_countable (n : ℕ) : Countable (K n) := by
  let : Countable (F n) := by
    change Countable (Quot _)
    infer_instance
  let images : K n → Fin (n+3) → F n := fun g i => g.val (FreeGroup.of i)
  have hinj : Function.Injective images := by
    intro f g h
    have e : f.val.toMonoidHom = g.val.toMonoidHom := by
      apply FreeGroup.ext_hom
      exact fun i => congrFun h i
    exact Subtype.ext (MulEquiv.ext fun w => DFunLike.congr_fun e w)
  exact hinj.countable

end K1417
