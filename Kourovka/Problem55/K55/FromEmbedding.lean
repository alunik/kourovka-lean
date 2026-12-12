import K55.ExampleOrbit
import K55.ActionBridge
import K55.TangentBridge
import Mathlib.RingTheory.EssentialFiniteness

/-! Assemble the example and the additive reduction of Appendix A.
The finite coefficient module here is the whole quotient algebra.
For the fiber construction one takes the span of the image in that module. -/

noncomputable section
open scoped TensorProduct
open SemidirectProduct Multiplicative
set_option autoImplicit false

namespace K55

abbrev Base (M : Type) [Group M] := ℚ ⊗[ℤ] Crossed.Ring M

def baseAction {M : Type} [Group M] (φ : G →* MulAut M) : Γ →* RingAut (Base M) :=
  (rationalAut (Crossed.Ring M)).comp ((groupRingAction (Abelianization M)).comp
    ((abAction M).comp (φ.comp inr)))

theorem from_embedding {M : Type} [Group M] [Group.FG M] [IsMulCommutative (commutator M)]
    (φ : G →* MulAut M) (hi : Function.Injective φ) :
    ∃ (W : Type) (_ : CommRing W) (_ : Algebra (Base M) W) (_ : Module.Finite (Base M) W)
      (ψ : Γ →* RingAut W) (f : A →+ W),
      f ≠ 0 ∧
      (∀ g a, ψ g (f a) = f (act g a)) ∧
      (∀ g r, ψ g (algebraMap (Base M) W r) = algebraMap (Base M) W (baseAction φ g r)) := by
  obtain ⟨C, _, _, _, _, ι, δ, hι, he, hd⟩ :=
    exists_algebra_action (φ.comp inl) (φ.comp inr) action
      (G.comp_inl_injective φ hi) A.squares A.pow_injective (G.conj_inl φ)
  let : IsNoetherianRing (ℚ ⊗[ℤ] C) := Algebra.EssFiniteType.isNoetherianRing ℚ _
  have h₀ : ∃ a : Multiplicative A, a ≠ 1 := by
    exact ⟨ofAdd v₀,fun hh => v₀_ne_zero (congrArg toAdd hh)⟩
  obtain ⟨e,_,⟨a, ha⟩,heq⟩ :=
    Tangent.exists_additive ι δ action hι h₀ A.squares A.pow_injective he
  let := rationalAlgebra (Crossed.Ring M) C
  let := rationalAlgebra_finite (Crossed.Ring M) C
  let W := Tangent.Space (Tangent.powerMap ι e)
  let f : A →+ W := {
    toFun x := Tangent.delta (Tangent.powerMap ι e) (ofAdd x)
    map_zero' := Tangent.delta_one _
    map_add' x y := Tangent.delta_mul _ (ofAdd x) (ofAdd y) }
  refine ⟨W, inferInstance, inferInstance, ?_, Tangent.action ι δ action he e, f, ?_, ?_, ?_⟩
  · exact Module.Finite.trans (ℚ ⊗[ℤ] C) W
  · exact fun hf => ha (DFunLike.congr_fun hf a.toAdd)
  · exact fun g x => heq g (ofAdd x)
  · intro g r
    let j := Ideal.Quotient.mk (Tangent.J (Tangent.powerMap ι e) ^ 2)
    let σ := groupRingAction _ (abAction M ((φ.comp inr) g))
    exact congrArg j (rationalAut_hom (algebraMap (Crossed.Ring M) C) σ (δ g) (hd g) r)

end K55
