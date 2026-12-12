import K55.LaurentFields
import K55.LaurentPolynomial

/-! Leading terms for a single rational variable over a stable subfield. -/

noncomputable section
namespace K55.Laurent
open Polynomial

variable {K ι : Type} [Field K] {E : Subfield K} {t x : K}

private def restr (τ : RingAut K) (h : ∀ x ∈ E, τ x ∈ E) : E →+* E :=
  (τ.toRingHom.comp E.subtype).codRestrict E (fun z => h _ z.property)

private theorem restr_commutes (τ : RingAut K) (h : ∀ x ∈ E, τ x ∈ E) :
    (algebraMap E K).comp (restr τ h) = τ.toRingHom.comp (algebraMap E K) := rfl

theorem integral_cocycle (hx : IsIntegral E x) (hx0 : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ b ∈ E, b ≠ 0 ∧ ∀ τ : RingAut K, (∀ y ∈ E, τ y ∈ E) →
      ∀ a ∈ E, a ≠ 0 → τ x = a * x → τ b = b * a ^ n := by
  let c := (minpoly E x).coeff 0
  refine ⟨_, minpoly.natDegree_pos hx, c.val, c.property, ?_, ?_⟩
  · exact fun hh => minpoly.coeff_zero_ne_zero hx hx0 (Subtype.ext hh)
  intro τ hτ a ha ha0 ht
  let a' : E := ⟨a,ha⟩
  have h0 : a' ≠ 0 := fun he => ha0 (congrArg Subtype.val he)
  exact congrArg Subtype.val (minpoly_constant (restr_commutes τ hτ) ht h0 hx)

theorem rational_expression (hx : x ∈ Subfield.closure ((E : Set K) ∪ {t})) :
    ∃ p q : Polynomial E, aeval t q ≠ 0 ∧ x = aeval t p / aeval t q := by
  let R := (aeval (R := E) t).toRingHom.range
  have hs : (E : Set K) ∪ {t} ⊆ (R : Set K) := by
    rintro y (hy | rfl)
    · exact ⟨C (⟨y, hy⟩ : E), aeval_C _ _⟩
    · exact ⟨X, aeval_X _⟩
  obtain ⟨a,⟨p,rfl⟩,b,⟨q,rfl⟩,h₀,h₁⟩ := fractions_closure (R := R)
    (fun y hy => ⟨y, hs hy, 1, R.one_mem, one_ne_zero, (div_one y).symm⟩) x hx
  exact ⟨p,q,h₀,h₁⟩

private theorem shift_clear {z : ℤ} {b c : K} (ht : t ≠ 0) (hz : b = c * t ^ z) :
    ∃ m n : ℕ, (m = n → z = 0) ∧ b * t ^ m = c * t ^ n := by
  obtain ⟨k, rfl | rfl⟩ := z.eq_nat_or_neg
  · exact ⟨0,k,fun h => by simp [← h],by simpa using hz⟩
  · refine ⟨k,0,fun h => by simp [h],?_⟩
    rw [hz, zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht), pow_zero]

/-- An eigenfunction for a monomial multiplier has the same multiplier as
the quotient of its leading terms. The multiplier is independent of t. -/
theorem rational_cocycle (ht : Transcendental E t) (ht0 : t ≠ 0)
    (hx : x ∈ Subfield.closure ((E : Set K) ∪ {t})) (hx0 : x ≠ 0) :
    ∃ r s : ℕ, ∃ b ∈ E, b ≠ 0 ∧ ∀ τ : RingAut K, (∀ y ∈ E, τ y ∈ E) →
      ∀ a ∈ E, a ≠ 0 → τ t = a * t →
      ∀ w ∈ E, w ≠ 0 → ∀ j : ℤ, τ x = x * w * t ^ j →
      j = 0 ∧ τ b * a ^ r = b * w * a ^ s := by
  obtain ⟨p,q,hq,rfl⟩ := rational_expression hx
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hp0 : p ≠ 0 := by rintro rfl; simp at hx0
  let c := p.leadingCoeff / q.leadingCoeff
  have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hp0) (leadingCoeff_ne_zero.mpr hq0)
  refine ⟨p.natDegree,q.natDegree,c.val,c.property,fun h => hc (Subtype.ext h), ?_⟩
  intro τ hτ a ha ha0 hta w hw hw0 j hxw
  obtain ⟨m,n,hj,he⟩ := shift_clear ht0 hxw
  have hqτ : τ (aeval t q) ≠ 0 := (map_ne_zero τ).mpr hq
  rw [map_div₀] at he
  have he' : τ (aeval t p) * aeval t q * t ^ m = aeval t p * τ (aeval t q) * w * t ^ n := by
    field_simp at he
    convert he using 1 <;> ring
  have ha' : (⟨a,ha⟩ : E) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  have hw' : (⟨w,hw⟩ : E) ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  obtain ⟨hm,hlead⟩ := rational_compare (restr_commutes τ hτ) hta hp0 hq0 ha' hw' ht m n he'
  exact ⟨hj hm, congrArg Subtype.val hlead⟩

end K55.Laurent
