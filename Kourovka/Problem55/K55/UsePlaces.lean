import K55.Descent
import K55.ResiduePlaces

/-! For the last variable the pair of places suffices for the induction step. -/
set_option autoImplicit false
namespace K55
open Residue Laurent

theorem use_places {K : Type} [Field K] [CharZero K] {τ : Bool → RingAut K} {E : Subfield K}
    {R : Subring K} (H : Tower τ E R) (t : K) (ht : Transcendental E t)
    (ha : ∀ i, ∃ a ∈ R, a⁻¹ ∈ R ∧ τ i t = a * t)
    (hgen : Subfield.closure ((E : Set K) ∪ {t}) = ⊤)
    (P : Places E R t (τ false) (τ true) (lower H false) (lower H true))
    (B : Bad (Raise R t) (τ false) (τ true)) :
    Bad (R.comap E.subtype) (lower H false) (lower H true) := by
  have hT : Tower τ ⊤ (Raise R t) := hgen ▸ Tower.step H t ht ha
  have : IsNoetherianRing P.step.T := hT.noetherian
  have : IsFractionRing P.step.T K := by
    apply IsFractionRing.of_field
    intro x
    obtain ⟨a,ha,b,hb,_,e⟩ := hT.fractions x trivial
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,e⟩
  have := P.noetherian
  have := P.fractions
  exact descend P.step P.constants P.compatible P.w P.u rfl P.hθ P.hv P.hu
    P.hw2 P.hu2 P.hα P.hβ P.hα' P.hβ' B

end K55

