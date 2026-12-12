import Mathlib

namespace K55.Laurent

/-- A triangular Laurent tower inside a single ambient field. -/
inductive Tower {K ι : Type} [Field K] (τ : ι → RingAut K) :
    Subfield K → Subring K → Prop
  | base (E : Subfield K) (h : ∀ i, ∀ x ∈ E, τ i x = x) :
      Tower τ E E.toSubring
  | step {E : Subfield K} {R : Subring K} (prev : Tower τ E R)
      (t : K) (ht : Transcendental E t)
      (hτ : ∀ i, ∃ a ∈ R, a⁻¹ ∈ R ∧ τ i t = a * t) :
      Tower τ (Subfield.closure ((E : Set K) ∪ {t}))
        (Subring.closure ((R : Set K) ∪ {t, t⁻¹}))

end K55.Laurent
