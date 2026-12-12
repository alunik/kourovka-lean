import K55.ActionLinear
import K55.ActionAlgebra

noncomputable section

open scoped IsMulCommutative
namespace K55

/-- The induced automorphism of the integral group algebra. -/
def groupRingAction (B : Type) [CommGroup B] : MulAut B →* RingAut (MonoidAlgebra ℤ B) where
  toFun e := (MonoidAlgebra.domCongr ℤ ℤ e).toRingEquiv
  map_one' := by
    change (MonoidAlgebra.domCongr ℤ ℤ (1 : MulAut B)).toRingEquiv = 1
    rw [MulAut.one_def, MonoidAlgebra.domCongr_refl]
    rfl
  map_mul' e f := by
    change (MonoidAlgebra.domCongr ℤ ℤ (e * f)).toRingEquiv = _
    rw [MulAut.mul_def, ← MonoidAlgebra.trans_domCongr_domCongr]
    rfl

variable {A G M : Type} [CommGroup A] [Group G] [Group M] [Group.FG M]
  [IsMulCommutative (commutator M)]

private theorem assemble {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Finite R V] [Algebra.FiniteType ℤ R]
    (ψ : A →* (V ≃ₗ[R] V)) (τ : G →* (V ≃ₗ[ℤ] V)) (σ : G →* RingAut R)
    (α : G →* MulAut A) (hψi : Function.Injective ψ)
    (hscalar : ∀ g r v, τ g (r • v) = σ g r • τ g v)
    (hconj : ∀ g a v, τ g (ψ a v) = ψ (α g a) (τ g v)) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C)
      (_ : Module.Finite R C) (_ : Algebra.FiniteType ℤ C)
      (ι : A →* C) (δ : G →* RingAut C),
      Function.Injective ι ∧
      (∀ g a, δ g (ι a) = ι (α g a)) ∧
      (∀ g r, δ g (algebraMap R C r) = algebraMap R C (σ g r)) := by
  have := Algebra.FiniteType.isNoetherianRing ℤ R
  obtain ⟨δ, _, hbase, hact⟩ := exists_action_actedSubalg ψ τ σ hscalar
    (fun g a => ⟨α g a, hconj g a⟩)
  let inst : CommRing (actedSubalg ψ) := { (inferInstance : Ring (actedSubalg ψ)) with
    mul_comm := fun a b => IsMulCommutative.is_comm.comm a b }
  exact ⟨actedSubalg ψ, inferInstance, inferInstance, actedSubalg_finite ψ,
    actedSubalg_finiteType ψ, actsInAlg ψ, δ, actsInAlg_injective ψ hψi,
    fun g a => hact g a (α g a) (hconj g a), hbase⟩

/-- Any normalized embedded two-divisible torsion-free abelian group in the
automorphism group of `M` has a faithful multiplicative realization in a
commutative algebra finite over the group algebra of the abelianization.
The normalizer acts compatibly on this algebra. -/
theorem exists_algebra_action (φ : A →* MulAut M) (γ : G →* MulAut M) (α : G →* MulAut A)
    (hinj : Function.Injective φ)
    (hs : ∀ a : A, ∃ b, a = b ^ 2)
    (ht : ∀ d : ℕ, 0 < d → Function.Injective (fun a : A => a ^ d))
    (hnorm : ∀ g a, γ g * φ a * (γ g)⁻¹ = φ (α g a)) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra (Crossed.Ring M) C)
      (_ : Module.Finite (Crossed.Ring M) C) (_ : Algebra.FiniteType ℤ C)
      (ι : A →* C) (δ : G →* RingAut C),
      Function.Injective ι ∧
      (∀ g a, δ g (ι a) = ι (α g a)) ∧
      (∀ g r, δ g (algebraMap (Crossed.Ring M) C r) =
        algebraMap (Crossed.Ring M) C (groupRingAction _ (abAction M (γ g)) r)) := by
  have hfg : Group.FG (Abelianization M) := Group.fg_of_surjective
    (f := Abelianization.of) (QuotientGroup.mk'_surjective (commutator M))
  have hmfg : Monoid.FG (Abelianization M) := Group.fg_iff_monoid_fg.mp hfg
  have hft : Algebra.FiniteType ℤ (Crossed.Ring M) :=
    MonoidAlgebra.finiteType_of_fg
  have hfgD : Module.Finite (Crossed.Ring M) (Crossed.D M) := Crossed.finite_D
  obtain ⟨d, _, ψ, hψi, hψ⟩ := Crossed.exists_linear_powers φ hinj hs ht
  let τ := (Crossed.action M).comp γ
  let σ := (groupRingAction (Abelianization M)).comp ((abAction M).comp γ)
  have hscalar (g : G) (r : Crossed.Ring M) (v : Crossed.D M) :
      τ g (r • v) = σ g r • τ g v := Crossed.action_smul (γ g) r v
  have hconj (g : G) (a : A) (v : Crossed.D M) :
      τ g (ψ a v) = ψ (α g a) (τ g v) :=
    Crossed.linear_powers_conjugate φ d ψ hψ (γ g) a (α g a) (hnorm g a) v
  exact @assemble A G _ _ (Crossed.Ring M) (Crossed.D M) _ _ _ hfgD hft
    ψ τ σ α hψi hscalar hconj

end K55
