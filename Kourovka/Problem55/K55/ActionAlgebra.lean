import Mathlib

/-!
The commutative algebra of an abelian family of linear automorphisms.
We also record how all semilinear normalizers act on this algebra.
-/

noncomputable section

namespace K55

variable {R V A : Type} [CommRing R] [AddCommGroup V] [Module R V] [CommGroup A]
variable (ρ : A →* (V ≃ₗ[R] V))

def actionEnd : A →* Module.End R V where
  toFun a := (ρ a).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul]; rfl

def actedSubalg : Subalgebra R (Module.End R V) :=
  Algebra.adjoin R (Set.range (actionEnd ρ))

instance actedSubalg_comm : IsMulCommutative (actedSubalg ρ) := by
  apply Algebra.isMulCommutative_adjoin
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
  show actionEnd ρ a * actionEnd ρ b = actionEnd ρ b * actionEnd ρ a
  rw [← map_mul, ← map_mul, mul_comm a b]

open scoped IsMulCommutative

instance actedSubalg_finite [IsNoetherianRing R] [Module.Finite R V] :
    Module.Finite R (actedSubalg ρ) := by
  have : IsNoetherian R (Module.End R V) :=
    inferInstanceAs (IsNoetherian R (V →ₗ[R] V))
  exact Module.Finite.iff_fg.mpr
    (IsNoetherian.noetherian (actedSubalg ρ).toSubmodule)

theorem actedSubalg_finiteType [Algebra.FiniteType ℤ R] [Module.Finite R V] :
    Algebra.FiniteType ℤ (actedSubalg ρ) := by
  have := Algebra.FiniteType.isNoetherianRing ℤ R
  exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℤ R)
    (inferInstance : Algebra.FiniteType R (actedSubalg ρ))

def actsInAlg : A →* actedSubalg ρ where
  toFun a := ⟨actionEnd ρ a, Algebra.subset_adjoin (Set.mem_range_self a)⟩
  map_one' := Subtype.ext (map_one (actionEnd ρ))
  map_mul' a b := Subtype.ext (map_mul (actionEnd ρ) a b)

@[simp] theorem actsInAlg_apply (a : A) (v : V) :
    (actsInAlg ρ a).val v = ρ a v := rfl

theorem actsInAlg_injective (hi : Function.Injective ρ) : Function.Injective (actsInAlg ρ) := by
  intro a b h
  apply hi
  exact LinearEquiv.ext fun v => congrArg (fun f : actedSubalg ρ => f.val v) h

theorem actsInAlg_unit (a : A) : IsUnit (actsInAlg ρ a) :=
  (Group.isUnit a).map (actsInAlg ρ)

theorem actsInAlg_squares (hsq : ∀ a : A, ∃ b : A, a = b ^ 2) (a : A) :
    ∃ b : A, actsInAlg ρ a = (actsInAlg ρ b) ^ 2 := by
  obtain ⟨b, rfl⟩ := hsq a
  exact ⟨b, map_pow (actsInAlg ρ) b 2⟩

section Normalizer

variable {G : Type} [Group G] (τ : G →* (V ≃ₗ[ℤ] V)) (σ : G →* RingAut R)
    (hscalar : ∀ g r v, τ g (r • v) = σ g r • τ g v)
    (hnorm : ∀ g a, ∃ b, ∀ v, τ g (ρ a v) = ρ b (τ g v))

include hscalar hnorm in
private theorem conjugate_exists (g : G) (x : actedSubalg ρ) :
    ∃ y : actedSubalg ρ, ∀ v, y.val (τ g v) = τ g (x.val v) := by
  obtain ⟨x,hx⟩ := x
  change x ∈ Algebra.adjoin R (Set.range (actionEnd ρ)) at hx
  change ∃ y : actedSubalg ρ, ∀ v, y.val (τ g v) = τ g (x v)
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hnorm g a
    exact ⟨actsInAlg ρ b, fun v => (hb v).symm⟩
  | algebraMap r =>
    exact ⟨algebraMap R (actedSubalg ρ) (σ g r), fun v => (hscalar g r v).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨w, hw⟩ := hy
    refine ⟨u + w, fun v => ?_⟩
    change u.val (τ g v) + w.val (τ g v) = τ g (x v + y v)
    rw [hu, hw, map_add]
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨w, hw⟩ := hy
    refine ⟨u * w, fun v => ?_⟩
    change u.val (w.val (τ g v)) = τ g (x (y v))
    rw [hw, hu]

private theorem acted_ext (g : G) {x y : actedSubalg ρ}
    (h : ∀ v, x.val (τ g v) = y.val (τ g v)) : x = y := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  obtain ⟨v,rfl⟩ := (τ g).surjective v
  exact h v

include hscalar hnorm in
theorem exists_action_actedSubalg :
    ∃ δ : G →* RingAut (actedSubalg ρ),
      (∀ g x v, (δ g x).val (τ g v) = τ g (x.val v)) ∧
      (∀ g r, δ g (algebraMap R (actedSubalg ρ) r) =
        algebraMap R (actedSubalg ρ) (σ g r)) ∧
      (∀ g a b, (∀ v, τ g (ρ a v) = ρ b (τ g v)) →
        δ g (actsInAlg ρ a) = actsInAlg ρ b) := by
  classical
  choose T hT using conjugate_exists ρ τ σ hscalar hnorm
  have h1 (x : actedSubalg ρ) : T 1 x = x := by
    apply acted_ext ρ τ 1
    intro v
    rw [hT, map_one]
    rfl
  have hmul (g h : G) (x : actedSubalg ρ) : T (g*h) x = T g (T h x) := by
    apply acted_ext ρ τ (g*h)
    intro v
    rw [hT, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hT, hT]
  let E (g : G) : RingAut (actedSubalg ρ) := {
    toFun := T g
    invFun := T g⁻¹
    left_inv := fun x => by rw [← hmul, inv_mul_cancel, h1]
    right_inv := fun x => by rw [← hmul, mul_inv_cancel, h1]
    map_add' := by
      intro x y
      apply acted_ext ρ τ g
      intro v
      change (T g (x+y)).val (τ g v) = (T g x).val (τ g v) + (T g y).val (τ g v)
      rw [hT, hT, hT]
      exact map_add (τ g) (x.val v) (y.val v)
    map_mul' := by
      intro x y
      apply acted_ext ρ τ g
      intro v
      change (T g (x*y)).val (τ g v) = (T g x).val ((T g y).val (τ g v))
      rw [hT, hT, hT]
      rfl }
  let δ : G →* RingAut (actedSubalg ρ) := {
    toFun := E
    map_one' := RingEquiv.ext h1
    map_mul' g h := RingEquiv.ext (hmul g h) }
  refine ⟨δ, hT, ?_, ?_⟩
  · intro g r
    apply acted_ext ρ τ g
    intro v
    exact (hT g _ v).trans (hscalar g r v)
  · intro g a b hab
    apply acted_ext ρ τ g
    intro v
    exact (hT g _ v).trans (hab v)

end Normalizer

end K55
