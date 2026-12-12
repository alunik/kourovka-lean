import K55.Action
import K55.ActionPower

/-!
Restriction of the faithful crossed action to any embedded torsion-free
abelian group in which every element has a square root.
-/

noncomputable section
open scoped IsMulCommutative

namespace K55
namespace Crossed

variable {M A : Type} [Group M] [Group.FG M] [IsMulCommutative (commutator M)]
    [CommGroup A]

omit [IsMulCommutative (commutator M)] in
theorem powers_trivial_on_abelianization (φ : A →* MulAut M)
    (hs : ∀ a : A, ∃ b, a = b ^ 2) :
    ∃ d : ℕ, 0 < d ∧ ∀ a, abAction M (φ (a ^ d)) = 1 := by
  have : Group.FG (Abelianization M) := Group.fg_of_surjective
    (f := Abelianization.of) (QuotientGroup.mk'_surjective (commutator M))
  let ψ := (abAction M).comp φ
  have ht (a : A) : ∃ b, ψ a = (ψ b) ^ 2 := by
    obtain ⟨b, rfl⟩ := hs a
    exact ⟨b, map_pow ψ b 2⟩
  obtain ⟨d, hd, h⟩ := aut_bounded_of_squares ψ ht
  refine ⟨d, hd, fun a => ?_⟩
  change ψ (a ^ d) = 1
  exact (map_pow ψ a d).trans (h a)

omit [Group.FG M] in
theorem linear_on_kernel {e : MulAut M} (he : abAction M e = 1)
    (r : Ring M) (v : D M) : action M e (r • v) = r • action M e v := by
  rw [action_smul, he, MulAut.one_def, MonoidAlgebra.domCongr_refl]
  rfl

/-- A common power makes the given abelian action linear, preserving faithfulness. -/
theorem exists_linear_powers (φ : A →* MulAut M) (hinj : Function.Injective φ)
    (hs : ∀ a : A, ∃ b, a = b ^ 2)
    (ht : ∀ d : ℕ, 0 < d → Function.Injective (fun a : A => a ^ d)) :
    ∃ (d : ℕ) (_ : 0 < d) (ψ : A →* (D M ≃ₗ[Ring M] D M)),
      Function.Injective ψ ∧ ∀ a v, ψ a v = action M (φ (a ^ d)) v := by
  obtain ⟨d, hd, he⟩ := powers_trivial_on_abelianization φ hs
  let f (a : A) : D M ≃ₗ[Ring M] D M :=
    (action M (φ (a ^ d))).toAddEquiv.toLinearEquiv (linear_on_kernel (he a))
  let ψ : A →* (D M ≃ₗ[Ring M] D M) := {
    toFun := f
    map_one' := by
      apply LinearEquiv.ext
      intro v
      change action M (φ (1 ^ d)) v = v
      rw [one_pow, map_one, map_one]
      rfl
    map_mul' := by
      intro a b
      apply LinearEquiv.ext
      intro v
      change action M (φ ((a * b) ^ d)) v =
        action M (φ (a ^ d)) (action M (φ (b ^ d)) v)
      rw [mul_pow, map_mul, map_mul]
      rfl }
  refine ⟨d, hd, ψ, ?_, fun _ _ => rfl⟩
  intro a b h
  apply ht d hd
  apply hinj
  apply action_injective
  exact LinearEquiv.ext fun v => DFunLike.congr_fun h v

omit [Group.FG M] in
theorem linear_powers_conjugate (φ : A →* MulAut M) (d : ℕ)
    (ψ : A →* (D M ≃ₗ[Ring M] D M))
    (hψ : ∀ a v, ψ a v = action M (φ (a ^ d)) v)
    (e : MulAut M) (a b : A) (h : e * φ a * e⁻¹ = φ b) (v : D M) :
    action M e (ψ a v) = ψ b (action M e v) := by
  have hk : e * φ (a ^ d) = φ (b ^ d) * e := by
    rw [map_pow, map_pow, ← h, conj_pow, inv_mul_cancel_right]
  rw [hψ, hψ]
  have hh := congrArg (action M) hk
  rw [map_mul, map_mul] at hh
  exact DFunLike.congr_fun hh v

end Crossed
end K55
