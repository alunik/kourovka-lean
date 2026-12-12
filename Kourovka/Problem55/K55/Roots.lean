import K55.RootsAlgebraic
import K55.RootsHeight
import K55.RootsBaseChange
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
## A common exponent for units admitting roots of every dyadic order

The argument first works over fields essentially of finite type over the integers.
Taking the product of the exponents for the finitely many minimal primes gives
a common exponent modulo the nilradical of any finite type integer algebra.
-/

namespace K55

private theorem lift_dyadic_exponent (k E : Type*) [Field k] [Field E] [Algebra k E]
    [Algebra.EssFiniteType k E]
    (h : ∃ e : ℕ, 0 < e ∧ ∀ x : algebraicClosure k E, x ≠ 0 →
      (∀ n : ℕ, ∃ y : algebraicClosure k E, y ^ (2 ^ n : ℕ) = x) → x ^ e = 1) :
    ∃ e : ℕ, 0 < e ∧ ∀ x : E, x ≠ 0 →
      (∀ n : ℕ, ∃ y : E, y ^ (2 ^ n : ℕ) = x) → x ^ e = 1 := by
  obtain ⟨e, he, h⟩ := h
  refine ⟨e, he, fun x hx hr ↦ ?_⟩
  let u : algebraicClosure k E :=
    ⟨x, mem_algebraicClosure_iff.mpr (isAlgebraic_of_all_dyadic_roots k hr)⟩
  have hu : u ≠ 0 := fun h0 ↦ hx (congrArg Subtype.val h0)
  simpa only [IntermediateField.coe_pow, IntermediateField.coe_one, u] using
    congrArg Subtype.val (h u hu (roots_in_algebraicClosure u hr))

/-- Field version. In positive characteristic all algebraic elements lie in a
single finite field. In characteristic zero they lie in a single number field. -/
theorem field_dyadic_exponent (E : Type*) [Field E] [Algebra.EssFiniteType ℤ E] :
    ∃ e : ℕ, 0 < e ∧ ∀ x : E, x ≠ 0 →
      (∀ n : ℕ, ∃ y : E, y ^ (2 ^ n : ℕ) = x) → x ^ e = 1 := by
  rcases CharP.exists' E with hzero | ⟨p, hp, hchar⟩
  · have : Algebra.EssFiniteType ℚ E := Algebra.EssFiniteType.of_comp ℤ ℚ E
    have : Module.Finite ℚ (algebraicClosure ℚ E) := finite_algebraicClosure ℚ E
    have : NumberField (algebraicClosure ℚ E) := {}
    exact lift_dyadic_exponent ℚ E (numberField_dyadic_exponent _)
  · let := ZMod.algebra E p
    have : Algebra.EssFiniteType (ZMod p) E := Algebra.EssFiniteType.of_comp ℤ (ZMod p) E
    have : Module.Finite (ZMod p) (algebraicClosure (ZMod p) E) :=
      finite_algebraicClosure _ _
    have : Finite (algebraicClosure (ZMod p) E) := Module.finite_of_finite (ZMod p)
    let := Fintype.ofFinite (algebraicClosure (ZMod p) E)
    exact lift_dyadic_exponent (ZMod p) E
      ⟨Fintype.card (algebraicClosure (ZMod p) E) - 1,
        Nat.sub_pos_of_lt Fintype.one_lt_card,
        fun x hx _ ↦ FiniteField.pow_card_sub_one_eq_one x hx⟩

/-- The fraction field of a finite type integral domain over the integers. -/
theorem fractionRing_dyadic_exponent (R : Type*) [CommRing R] [IsDomain R]
    [Algebra.FiniteType ℤ R] :
    ∃ e : ℕ, 0 < e ∧ ∀ x : FractionRing R, x ≠ 0 →
      (∀ n : ℕ, ∃ y : FractionRing R, y ^ (2 ^ n : ℕ) = x) → x ^ e = 1 := by
  have : Algebra.EssFiniteType R (FractionRing R) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors R)
  have ht : Algebra.EssFiniteType ℤ (FractionRing R) := Algebra.EssFiniteType.comp ℤ R _
  refine @field_dyadic_exponent (FractionRing R) _ ?_
  convert ht using 1
  exact Subsingleton.elim _ _

theorem domain_dyadic_exponent (R : Type*) [CommRing R] [IsDomain R]
    [Algebra.FiniteType ℤ R] :
    ∃ e : ℕ, 0 < e ∧ ∀ x : R, x ≠ 0 →
      (∀ n : ℕ, ∃ y : R, y ^ (2 ^ n : ℕ) = x) → x ^ e = 1 := by
  obtain ⟨e, he, h⟩ := fractionRing_dyadic_exponent R
  refine ⟨e, he, fun x hx hr ↦ ?_⟩
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective _ _
  apply hf
  rw [map_pow, map_one]
  apply h _ (fun h0 ↦ hx (hf (h0.trans (map_zero f).symm)))
  intro n
  obtain ⟨y, hy⟩ := hr n
  exact ⟨f y, by rw [← map_pow, hy]⟩

/-- One exponent puts all infinitely dyadically divisible units in the
identity class modulo the nilradical. This includes rings with torsion. -/
theorem ring_dyadic_exponent (R : Type*) [CommRing R] [Algebra.FiniteType ℤ R] :
    ∃ e : ℕ, 0 < e ∧ ∀ x : R, IsUnit x →
      (∀ n : ℕ, ∃ y : R, y ^ (2 ^ n : ℕ) = x) → IsNilpotent (x ^ e - 1) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  have : Finite (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  let P (p : minimalPrimes R) (d : ℕ) :=
    ∀ x : R ⧸ p.val, x ≠ 0 → (∀ n : ℕ, ∃ y : R ⧸ p.val, y ^ (2 ^ n : ℕ) = x) → x ^ d = 1
  have hex (p : minimalPrimes R) : ∃ d, 0 < d ∧ P p d := by
    have : p.val.IsPrime := IsMinimalPrime.isPrime p.property
    have ht : Algebra.FiniteType ℤ (R ⧸ p.val) := inferInstance
    refine @domain_dyadic_exponent (R ⧸ p.val) _ _ ?_
    convert ht using 1
    exact Subsingleton.elim _ _
  have hmul (p : minimalPrimes R) (d m : ℕ) (h : P p d) : P p (d * m) := by
    intro x hx hr
    rw [pow_mul, h x hx hr, one_pow]
  obtain ⟨e, he, h⟩ := common_positive_exponent P hex hmul
  refine ⟨e, he, fun x hx hr ↦ ?_⟩
  change x ^ e - 1 ∈ (⊥ : Ideal R).radical
  rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
  intro p hp
  have : p.IsPrime := IsMinimalPrime.isPrime hp
  let f := Ideal.Quotient.mk p
  rw [← Ideal.Quotient.mk_eq_one_iff_sub_mem, map_pow]
  apply h ⟨p, hp⟩ _ (hx.map f).ne_zero
  intro n
  obtain ⟨y, hy⟩ := hr n
  exact ⟨f y, by rw [← map_pow, hy]⟩

/-- A family of units closed under taking square roots has bounded exponent
modulo the nilradical. The indexing type carries no extra structure. -/
theorem ring_bounded_of_squares {R A : Type*} [CommRing R] [Algebra.FiniteType ℤ R]
    (ρ : A → R) (hu : ∀ a, IsUnit (ρ a)) (hs : ∀ a, ∃ b, ρ a = (ρ b) ^ 2) :
    ∃ e : ℕ, 0 < e ∧ ∀ a, IsNilpotent ((ρ a) ^ e - 1) := by
  obtain ⟨e, he, h⟩ := ring_dyadic_exponent R
  refine ⟨e, he, fun a ↦ h _ (hu a) ?_⟩
  intro n
  induction n generalizing a with
  | zero => exact ⟨ρ a, by rw [pow_zero, pow_one]⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := hs a
    obtain ⟨y, hy⟩ := ih b
    exact ⟨y, by rw [pow_succ, pow_mul, hy, ← hb]⟩

end K55
