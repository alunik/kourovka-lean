import K55.Residue
import K55.SlopePlace

/-! Interface between the two absolute values and residue descent. -/

noncomputable section
set_option autoImplicit false
namespace K55.Residue

variable {K : Type} [Field K]

abbrev polyRing (R : Subring K) (t : K) := Subring.closure ((R : Set K) ∪ {t})

abbrev laurentRing (R : Subring K) (t : K) := Subring.closure ((R : Set K) ∪ {t, t⁻¹})

structure Places (E : Subfield K) (R : Subring K) (t : K)
    (α β : K ≃+* K) (σ τ : E ≃+* E) where
  w : SlopePlace K
  u : SlopePlace K
  hθ : u.θ = w.θ
  hv : ∀ x : K, x ≠ 0 → ∃ z : ℤ, Real.log (w.v x) = w.θ * z
  hu : ∀ a ∈ laurentRing R t, a ≠ 0 → 1 ≤ w.v a * u.v a
  hwq : ∀ x : E, x ≠ 0 → w.v (x : K) = 1
  huq : ∀ x : E, x ≠ 0 → u.v (x : K) = 1
  hα : ∀ a, w.v (α a) = w.v a
  hβ : ∀ a, w.v (β a) = w.v a
  hα' : ∀ a, u.v (α a) = u.v a
  hβ' : ∀ a, u.v (β a) = u.v a
  noeth : IsNoetherianRing (polyRing R t)
  frac : IsFractionRing (polyRing R t) K
  inc : polyRing R t ≤ laurentRing R t
  t_pos : 0 < w.v t
  t_lt : w.v t < 1
  integral : ∀ a ∈ polyRing R t, w.v a ≤ 1
  divide : ∀ a ∈ polyRing R t, w.v a < 1 → ∃ b ∈ polyRing R t, a = t * b
  clear : ∀ a ∈ laurentRing R t, ∃ n : ℕ, t ^ n * a ∈ polyRing R t
  split : ∀ s ∈ polyRing R t, ∃ r ∈ R.comap E.subtype, ∃ b ∈ polyRing R t, s = (r : K) + t * b
  lower : ∀ x ∈ laurentRing R t, x⁻¹ ∈ laurentRing R t → w.v x = 1 →
    ∃ y ∈ R.comap E.subtype, y⁻¹ ∈ R.comap E.subtype ∧ (y : K) = x
  restrictP : ∀ x : E, α (x:K) = (σ x:K)
  restrictQ : ∀ x : E, β (x:K) = (τ x:K)
  commute : ∀ x, α (β x) = β (α x)
  factorP : ∃ a ∈ R.comap E.subtype, a⁻¹ ∈ R.comap E.subtype ∧ α t = (a : K) * t
  factorQ : ∃ b ∈ R.comap E.subtype, b⁻¹ ∈ R.comap E.subtype ∧ β t = (b : K) * t

namespace Places
variable {E : Subfield K} {R : Subring K} {t : K}
  {α β : K ≃+* K} {σ τ : E ≃+* E} (P : Places E R t α β σ τ)

def step : Step K where
  S := polyRing R t
  T := laurentRing R t
  t := t
  v := P.w.v
  inc := P.inc
  t_mem := Subring.subset_closure (Or.inr rfl)
  inv_mem := Subring.subset_closure (Or.inr (Or.inr rfl))
  t_pos := P.t_pos
  t_lt := P.t_lt
  integral := P.integral
  divide := P.divide
  clear := P.clear

def constants : Constants P.step E where
  R := R.comap E.subtype
  trivial := P.hwq
  mem _ hr := Subring.subset_closure (Or.inl hr)
  split := P.split

lemma compatible : Compatible P.constants α β σ τ where
  lower := P.lower
  restrictP := P.restrictP
  restrictQ := P.restrictQ
  commute x := (P.commute x).symm
  factorP := P.factorP
  factorQ := P.factorQ

lemma noetherian : IsNoetherianRing P.step.S := P.noeth
lemma fractions : IsFractionRing P.step.S K := P.frac

lemma hw2 [CharZero K] : P.w.v 2 = 1 := by
  rw [← map_ofNat E.subtype 2]; exact P.hwq 2 (by norm_num)
lemma hu2 [CharZero K] : P.u.v 2 = 1 := by
  rw [← map_ofNat E.subtype 2]; exact P.huq 2 (by norm_num)

end Places
end K55.Residue
