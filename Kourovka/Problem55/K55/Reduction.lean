import K55.FiniteImage

/-! The finite-dimensional obstruction obtained from any proposed embedding. -/
noncomputable section
set_option autoImplicit false
namespace K55
open K55.Fiber
open SemidirectProduct
open scoped TensorProduct

structure Factor (B K V : Type) [CommGroup B] [Field K] [AddCommGroup V] [Module K V] where
  ρ : Γ →* MulAut B
  L : Subgroup Γ
  xpow : ∃ m : ℕ, 0 < m ∧ Γ.X^m ∈ L
  ypow : ∃ m : ℕ, 0 < m ∧ Γ.Y^m ∈ L
  σ : L →* RingAut K
  j : B →* Kˣ
  gen : ∀ g b, σ g (j b).val = (j (ρ g.val b)).val
  frac : ∀ S : Subring K, (∀ a : ℚ, (a : K) ∈ S) → (∀ b, (j b).val ∈ S) →
    ∀ x : K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b
  op : L → V ≃+ V
  semi : ∀ g a x, op g (a • x) = σ g a • op g x
  f : A →+ V
  equiv : ∀ g a, op g (f a) = f (act g.val a)
  spans : Submodule.span K (Set.range f) = ⊤
  small : ∀ S : Subring K, (∀ a : ℚ, (a : K) ∈ S) → (∀ b, (j b).val ∈ S) → Small S f
  survives : Set.Infinite {n : ℕ | f (v n) ≠ 0}

open OrbitImage

theorem factor_of_embedding {M : Type} [Group M] [Group.FG M]
    [IsMulCommutative (commutator M)] (φ : G →* MulAut M) (hi : Function.Injective φ) :
    ∃ (B K V : Type) (_ : CommGroup B) (_ : Group.FG B) (_ : Field K) (_ : CharZero K)
      (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V),
      Nonempty (Factor B K V) := by
  have hfg : Group.FG (Abelianization M) :=
    Group.fg_of_surjective (f := Abelianization.of) (QuotientGroup.mk'_surjective (commutator M))
  have hmfg : Monoid.FG (Abelianization M) := Group.fg_iff_monoid_fg.mp hfg
  have hft : Algebra.FiniteType ℤ (Crossed.Ring M) := MonoidAlgebra.finiteType_of_fg
  have : IsNoetherianRing (Base M) := Algebra.EssFiniteType.isNoetherianRing ℚ _
  obtain ⟨W,_,_,_,ψ,F,hF,hψ,hr⟩ := from_embedding φ hi
  obtain ⟨U,_,_,_,⟨D⟩⟩ := restrict_image (baseAction φ) ψ F hF hψ hr
  obtain ⟨p,hp⟩ := D.component
  let q := algebraMap (Base M) (K p)
  let ρ := (abAction M).comp (φ.comp inr)
  have : CharZero (K p) :=
    by
      let j := q.comp (algebraMap ℚ (Base M))
      constructor
      intro a b h
      apply (Nat.cast_injective (R := ℚ))
      apply j.injective
      rwa [map_natCast,map_natCast]
  refine ⟨Abelianization M, K p, V p, inferInstance, hfg, inferInstance, this,
    inferInstance, inferInstance, inferInstance,
    ⟨ρ,fixes p _, D.period p Γ.X, D.period p Γ.Y, scalars p _, gens q, ?_, ?_,
      D.opV p, D.opV_semi p, D.proj p, D.opV_apply p, D.proj_span p, ?_, hp⟩⟩
  · intro g b
    change scalar p p _ (fixed p (baseAction φ) g) (q (gen _ b)) = q (gen _ (ρ g.val b))
    exact (scalar_map _ _ _).trans (congrArg q (gen_action (ρ g.val) b))
  · intro S hQ hB x
    obtain ⟨a,b,hb,r⟩ := fraction p x
    exact ⟨q a, image_in q S hQ hB a, q b, image_in q S hQ hB b, hb, r⟩
  · intro S hQ hB
    exact small_of_finite D p S (image_in q S hQ hB)

end K55


