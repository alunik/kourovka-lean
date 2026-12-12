import Bergman.Group

/-! A quasi-identity valid after arbitrary products of subgroups and quotients. -/
set_option autoImplicit false
namespace Bergman
open scoped commutatorElement

def Law (A : Type*) [Group A] : Prop :=
  ∀ x h y k : A, ⁅x,h⁆ = 1 → ⁅h,k⁆ = 1 → ⁅h,y⁆ = ⁅x,k⁆ → ⁅x,⁅x,k⁆⁆ = 1

namespace G

private theorem vanish (x h y k : G)
    (r : det x h = 0) (s : det h k = 0) (u : det h y - det x k = 0) :
    det x k = 0 := by
  have ha : h.a * det x k = 0 := by
    unfold det at *
    linear_combination k.a * r + x.a * s
  have hb : h.b * det x k = 0 := by
    unfold det at *
    linear_combination k.b * r + x.b * s
  by_cases hw : det x k = 0
  · exact hw
  have a := (mul_eq_zero.mp ha).resolve_right hw
  have b := (mul_eq_zero.mp hb).resolve_right hw
  rw [← sub_eq_zero.mp u]
  simp [det, a, b]

private theorem span (r s u w : F) (z : r = 0 → s = 0 → u = 0 → w = 0) :
    ∃ i j l : ℕ, w = (i:F)*r + (j:F)*s + (l:F)*u := by
  by_cases hr : r = 0
  · by_cases hs : s = 0
    · by_cases hu : u = 0
      · exact ⟨0,0,0, by simp [z hr hs hu]⟩
      · exact ⟨0,0,(w/u).val, by simp [div_mul_cancel₀ _ hu]⟩
    · exact ⟨0,(w/s).val,0, by simp [div_mul_cancel₀ _ hs]⟩
  · exact ⟨(w/r).val,0,0, by simp [div_mul_cancel₀ _ hr]⟩

private theorem factor (x h y k : G) :
    ∃ i j l : ℕ, ⁅x,⁅x,k⁆⁆ =
      ⁅x^i,⁅x,h⁆⁆ * ⁅x^j,⁅h,k⁆⁆ * ⁅x^l,⁅h,y⁆ * ⁅x,k⁆⁻¹⁆ := by
  obtain ⟨i,j,l,e⟩ := span _ _ _ _ (vanish x h y k)
  refine ⟨i,j,l,?_⟩
  apply G.ext
  · simp
  · simp
  · simp [det]
  · simp only [br_d, br_a, br_b, br_c, mul_d, mul_c, mul_a, mul_b,
      inv_a, inv_b, inv_c, pow_a]
    linear_combination 2 * x.a * e

theorem factor_sub (S : Subgroup G) (x h y k : S) :
    ∃ p q r : S, ⁅x,⁅x,k⁆⁆ =
      ⁅p,⁅x,h⁆⁆ * ⁅q,⁅h,k⁆⁆ * ⁅r,⁅h,y⁆ * ⁅x,k⁆⁻¹⁆ := by
  obtain ⟨i,j,l,e⟩ := factor x h y k
  refine ⟨x^i, x^j, x^l, Subtype.ext ?_⟩
  change S.subtype ⁅x,⁅x,k⁆⁆ =
      S.subtype (⁅x^i,⁅x,h⁆⁆ * ⁅x^j,⁅h,k⁆⁆ * ⁅x^l,⁅h,y⁆ * ⁅x,k⁆⁻¹⁆)
  simp only [map_commutatorElement, map_mul, map_inv, map_pow]
  exact e
end G

theorem law_of_product {I : Type*} (S : I → Subgroup G) {Q : Type*} [Group Q]
    (π : (∀ i, S i) →* Q) (onto : Function.Surjective π) : Law Q := by
  intro X H Y K
  obtain ⟨x, rfl⟩ := onto X
  obtain ⟨h, rfl⟩ := onto H
  obtain ⟨y, rfl⟩ := onto Y
  obtain ⟨k, rfl⟩ := onto K
  intro r s u
  choose a b c abc using fun i => G.factor_sub (S i) (x i) (h i) (y i) (k i)
  have e : ⁅x,⁅x,k⁆⁆ =
      ⁅a,⁅x,h⁆⁆ * ⁅b,⁅h,k⁆⁆ * ⁅c,⁅h,y⁆ * ⁅x,k⁆⁻¹⁆ := funext abc
  simpa only [map_commutatorElement, map_mul, map_inv, r, s, u, mul_inv_cancel,
    commutatorElement_one_right, one_mul] using congrArg π e

theorem Law.pull {T Q : Type*} [Group T] [Group Q] (L : Law Q)
    (f : T →* Q) (hf : Function.Injective f) : Law T := by
  intro x h y k r s u
  apply hf
  rw [map_commutatorElement, map_commutatorElement, map_one]
  apply L (f x) (f h) (f y) (f k)
  · rw [← map_commutatorElement, r, map_one]
  · rw [← map_commutatorElement, s, map_one]
  · rw [← map_commutatorElement, ← map_commutatorElement, u]

end Bergman
