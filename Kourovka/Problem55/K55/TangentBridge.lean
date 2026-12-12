import K55.Roots
import K55.Tangent
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-! The unipotent common power and the additive representation fit together.
No assumption on the action of the normalizer on the scalar ring is needed here. -/
namespace K55.Tangent
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {A C Γ : Type*} [CommGroup A] [CommRing C] [Group Γ]

def powerMap (ι : A →* C) (e : ℕ) : A →* (ℚ ⊗[ℤ] C) where
  toFun a := rationalMap C ((ι a) ^ e)
  map_one' := by simp
  map_mul' a b := by simp [mul_pow]

theorem powerMap_ne_one (ι : A →* C) (hι : Function.Injective ι)
    (hp : ∀ d : ℕ, 0 < d → Function.Injective (fun a : A => a ^ d))
    {e : ℕ} (he : 0 < e) {a : A} (ha : a ≠ 1)
    (hu : IsNilpotent ((ι a) ^ e - 1)) :
    powerMap ι e a ≠ 1 := by
  apply rationalMap_ne_one hu
  intro h
  obtain ⟨n, hn, hpow⟩ := h.exists_pow_eq_one
  apply ha
  apply hp e he
  apply hp n hn
  apply hι
  simp only [map_pow, map_one, one_pow]
  exact hpow

theorem delta_equivariant (ι : A →* C) (δ : Γ →* RingAut C)
    (α : Γ →* MulAut A) (h : ∀ g a, δ g (ι a) = ι (α g a))
    (e : ℕ) (g : Γ) :
    ∀ a, rationalAut C (δ g) (powerMap ι e a) = powerMap ι e (α g a) := by
  intro a
  change rationalAut C (δ g) (rationalMap C ((ι a)^e)) = rationalMap C ((ι (α g a))^e)
  rw [rationalAut_map, map_pow, h]

def action (ι : A →* C) (δ : Γ →* RingAut C)
    (α : Γ →* MulAut A) (h : ∀ g a, δ g (ι a) = ι (α g a))
    (e : ℕ) : Γ →* RingAut (Space (powerMap ι e)) where
  toFun g := induced (powerMap ι e) (rationalAut C (δ g)) (α g)
    (delta_equivariant ι δ α h e g)
  map_one' := by
    apply RingEquiv.ext
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk _ (rationalAut C (δ 1) x) = Ideal.Quotient.mk _ x
    rw [map_one,map_one]
    rfl
  map_mul' g l := by
    apply RingEquiv.ext
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk _ (rationalAut C (δ (g*l)) x) =
      Ideal.Quotient.mk _ (rationalAut C (δ g) (rationalAut C (δ l) x))
    rw [map_mul,map_mul]
    rfl

theorem exists_additive [Algebra.FiniteType ℤ C] [IsNoetherianRing (ℚ ⊗[ℤ] C)]
    (ι : A →* C) (δ : Γ →* RingAut C) (α : Γ →* MulAut A)
    (hι : Function.Injective ι) (ha : ∃ a : A, a ≠ 1)
    (hs : ∀ a : A, ∃ b, a = b ^ 2)
    (hp : ∀ d : ℕ, 0 < d → Function.Injective (fun a : A => a ^ d))
    (h : ∀ g a, δ g (ι a) = ι (α g a)) :
    ∃ e : ℕ, 0 < e ∧
      (∃ a, delta (powerMap ι e) a ≠ 0) ∧
      (∀ g a, action ι δ α h e g (delta (powerMap ι e) a) =
        delta (powerMap ι e) (α g a)) := by
  have hs' (a : A) : ∃ b, ι a = (ι b)^2 := by
    obtain ⟨b,rfl⟩ := hs a
    exact ⟨b,map_pow ι b _⟩
  obtain ⟨e,he,hu⟩ := ring_bounded_of_squares (fun a => ι a)
    (fun a => (Group.isUnit a).map ι) hs'
  have hnil (a : A) : IsNilpotent (powerMap ι e a - 1) := by
    change IsNilpotent (rationalMap C ((ι a)^e) - 1)
    simpa only [map_sub, map_one] using (hu a).map (rationalMap C)
  obtain ⟨a,ha⟩ := ha
  refine ⟨e,he,delta_nonzero _ hnil ⟨a,powerMap_ne_one ι hι hp he ha (hu a)⟩,?_⟩
  intro g b
  exact induced_delta _ _ _ (delta_equivariant ι δ α h e g) b

end
end K55.Tangent
