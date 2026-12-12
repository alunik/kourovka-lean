import K1939.ExampleGroup
import K1939.Closure

/-! A quaternion action on the common kernel of two projections. -/
set_option autoImplicit false
open scoped commutatorElement
open Subgroup SemidirectProduct
namespace K1939
namespace Example

theorem act_z (b : B) (w : U) : (act b) (z w) = z (twisted b w) := by
  apply E.ext
  · change spin (toD b) 0 = 0
    simp [spin]
  · change weight b.j * 0 = 0
    exact mul_zero _
  · rfl

theorem conjugate_z (x : X) (w : U) :
    x * inl (z w) * x⁻¹ = inl (z (twisted x.right w)) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply SemidirectProduct.ext
  · simp only [mul_left,left_inl,right_inl,map_one,MulAut.one_apply,act_z]
    exact (central _ _).eq
  · simp

theorem trivial_twist (b : B) (hb : invisible b) (w : U) : twisted b w = w := by
  rcases hb with rfl | rfl
  · exact twist_identity _
  · exact (by decide : ∀ u : U, twisted ⟨2,2⟩ u = u) w

theorem fixes_Z (x : X) (h : invisible x.right) : Fixes Z ⊥ x := by
  intro u hu
  obtain ⟨w,rfl⟩ := of_Z hu
  rw [mem_bot, commutatorElement_def, conjugate_z, trivial_twist _ h, mul_inv_cancel]

theorem slice_Z : Slice ⊤ Z ⊥ := by
  refine ⟨bot_le, le_top, (normalizer_eq_top_iff.mpr inferInstance).ge,
    (normalizer_eq_top_iff.mpr inferInstance).ge, ?_, ?_⟩
  · intro u hu
    obtain ⟨w,rfl⟩ := of_Z hu
    exact fixes_Z _ (Or.inl rfl)
  · intro u hu
    obtain ⟨w,rfl⟩ := of_Z hu
    have h : ∀ a : U, (z a) ^ 5 = 1 := by decide
    rw [mem_bot, ← map_pow, h, map_one]

theorem pattern_Z : Pattern ⊤ Z ⊥ := by
  constructor
  · intro x _
    apply fixes_Z
    change invisible (rightHom (x ^ 4))
    rw [map_pow, fourth_B]
    exact Or.inl rfl
  · intro x _ y _
    let p : X →* B := rightHom
    rcases pairs_B (p x) (p y) with h | ⟨h,k⟩
    · left
      apply fixes_Z
      change invisible (p ⁅x,y⁆)
      rw [map_commutatorElement]
      exact h
    · right
      constructor
      · apply fixes_Z
        change invisible (p (⁅x,y⁆ * (x ^ 2)⁻¹))
        rw [map_mul, map_commutatorElement, map_inv, map_pow]
        exact h
      · apply fixes_Z
        change invisible (p (⁅x,y⁆ * (y ^ 2)⁻¹))
        rw [map_mul, map_commutatorElement, map_inv, map_pow]
        exact k

theorem quiet_twist (h : Quiet ⊤ Z ⊥) (x y : X) (w : U) :
    twisted ⁅x.right,y.right⁆ w = w := by
  let p : X →* B := rightHom
  have hz := h x (mem_top _) y (mem_top _) (inl (z w)) (in_Z _)
  rw [mem_bot, commutatorElement_def, conjugate_z, mul_inv_eq_one, inl_inj] at hz
  have hw : twisted (p ⁅x,y⁆) w = w := congrArg E.w hz
  rw [map_commutatorElement] at hw
  exact hw

theorem bad_X : ¬ Good X := by
  intro h
  have hq := h ⊤ Z ⊥ slice_Z pattern_Z
  have move : twisted ⁅(⟨1,0⟩ : B),(⟨0,1⟩ : B)⁆ (1,0) ≠ (1,0) := by decide
  apply move
  exact quiet_twist hq (inr ⟨1,0⟩) (inr ⟨0,1⟩) (1,0)

theorem finite_G₁ : Finite G₁ := Finite.of_equiv (V × D) equivProd.symm
theorem finite_G₂ : Finite G₂ := Finite.of_equiv (T × C) equivProd.symm

/-- The simultaneous projection embeds X/Z into the product of the good groups. -/
theorem good_quotient : F (X ⧸ Z) := by
  let fx := finite_X
  let f₁ := finite_G₁
  let f₂ := finite_G₂
  have aux (N : Subgroup X) [N.Normal] (h : N = (f.prod g).ker) : F (X ⧸ N) := by
    subst N
    exact F_of_injective (QuotientGroup.kerLift (f.prod g))
      (QuotientGroup.kerLift_injective _) (F_prod good_first good_second)
  exact aux Z (MonoidHom.ker_prod f g).symm

theorem good_frattini : F (X ⧸ frattini X) := by
  let fx := finite_X
  let q : X →* X ⧸ frattini X := QuotientGroup.mk' (frattini X)
  have h : Z ≤ q.ker := by
    unfold q
    rw [QuotientGroup.ker_mk']
    exact frattini_bound
  exact F_of_surjective (QuotientGroup.lift Z q h)
    (QuotientGroup.lift_surjective_of_surjective Z q
      (QuotientGroup.mk'_surjective _) h) good_quotient

end Example

open Example in
theorem failure :
    ∃ (X : Type) (_ : Group X) (_ : Finite X), F (X ⧸ frattini X) ∧ ¬ F X :=
  ⟨X, inferInstance, finite_X, good_frattini, fun h => bad_X h.2⟩

end K1939
