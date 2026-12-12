import ProdMin.Color
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Cofinality.Enum

/-!
# The index order and the cofinal family of finite masks

A regular infinite initial ordinal has strictly smaller bounded segments. Splitting its
underlying type into one copy of itself per finite mask therefore gives cofinal fibers.
-/

namespace ProdMin

open Cardinal Order

theorem cofinalMasks (I : Type) [LinearOrder I] [WellFoundedLT I]
    [IsRegularCardinalOrder I] [Infinite I] :
    ∃ D : I → Finset I, ∀ (s : Finset I) (x : I), ∃ y, x < y ∧ D y = s := by
  have hcard : #(Finset I × I) = #I := by
    rw [Cardinal.mk_prod, Cardinal.mk_finset_of_infinite, Cardinal.lift_id]
    exact Cardinal.mul_eq_self (Cardinal.aleph0_le_mk I)
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  refine ⟨fun y => (e.symm y).1, fun s x => ?_⟩
  have unbounded : ∃ i : I, x < e (s,i) := by
    by_contra h
    have hx (i : I) : e (s,i) ≤ x := le_of_not_gt fun hi => h ⟨i, hi⟩
    let f : I → Set.Iic x := fun i => ⟨e (s,i), hx i⟩
    have hf : Function.Injective f := by
      intro i j hij
      exact congrArg Prod.snd (e.injective (congrArg Subtype.val hij))
    exact (Cardinal.mk_Iic_lt x Cardinal.ord_cardinalMk (Cardinal.aleph0_le_mk I)).not_ge
      (Cardinal.mk_le_of_injective hf)
  obtain ⟨i, hi⟩ := unbounded
  exact ⟨e (s,i), hi, by simp⟩

/-- The order of type ω₂, together with the cofinal finite masks. -/
theorem prepare :
    ∃ I : Type, ∃ (_ : LinearOrder I), ∃ (_ : WellFoundedLT I),
      ∃ (_ : IsRegularCardinalOrder I), Nonempty I ∧ NoMaxOrder I ∧ #I = succ ℵ₁ ∧
        ∃ D : I → Finset I, ∀ (s : Finset I) (x : I), ∃ y, x < y ∧ D y = s := by
  let κ := succ (ℵ₁ : Cardinal.{0})
  have hκ : κ.IsRegular := Cardinal.isRegular_succ Cardinal.aleph0_lt_aleph_one.le
  let I := κ.ord.ToType
  have hI : #I = κ := Cardinal.mk_ord_toType κ
  have : Infinite I := Cardinal.aleph0_le_mk_iff.mp (hI.symm ▸ hκ.aleph0_le)
  have : IsRegularCardinalOrder I := ⟨by
    unfold I
    rw [Ordinal.type_toType, Ordinal.cof_toType, hκ.cof_ord]⟩
  exact ⟨I, inferInstance, inferInstance, inferInstance, inferInstance,
    Cardinal.noMaxOrder hκ.aleph0_le, hI, cofinalMasks I⟩

end ProdMin
