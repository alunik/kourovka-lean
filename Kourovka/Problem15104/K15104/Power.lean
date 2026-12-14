import K15104.Group

/-! The law on every lift, and the infinite-order product of two values. -/
set_option autoImplicit false
open scoped commutatorElement
namespace K15104

theorem map_word {G G' : Type*} [Group G] [Group G'] (f : G →* G') (x y : G) :
    f (word x y) = word (f x) (f y) := by
  simp only [word, innerWord, map_commutatorElement, map_mul, map_pow, map_inv]

namespace Aff
variable {A : Type} [AddCommGroup A]

theorem law (x y : Aff A) : word x y ^ (2 : ℕ) = 1 := by
  rcases dichotomy (proj x) (proj y) with e | e
  · have hc : proj (innerWord x y) = 1 := by
      simpa only [innerWord, map_commutatorElement, map_pow] using e
    have hd : proj (x * innerWord x y * x⁻¹) = 1 := by simp [hc]
    change (innerWord x y).lin = 1 at hc
    change (x * innerWord x y * x⁻¹).lin = 1 at hd
    have hw : word x y = 1 := by
      apply commutatorElement_eq_one_iff_mul_comm.mpr
      generalize innerWord x y = c at hc hd ⊢
      generalize x * c * x⁻¹ = d at hd ⊢
      apply Aff.ext
      · simp [hc, hd]
      · funext h
        simp [hc, hd, add_comm]
    rw [hw, one_pow]
  · rw [← map_word] at e
    change (word x y).lin = H.z at e
    rw [sq]
    apply Aff.ext
    · rw [lin_mul, e, H.zz, lin_one]
    · funext h
      rw [vec_mul, e, H.z_inv, odd, add_neg_cancel, vec_one]

def delta (h : H) : ℤ := (if h = 1 then 1 else 0) - (if h = H.z then 1 else 0)

theorem delta_odd (h : H) : delta (H.z * h) = -delta h := by
  have h₁ : H.z * h = 1 ↔ h = H.z := by rw [← eq_inv_mul_iff_mul_eq, H.z_inv, mul_one]
  have h₂ : H.z * h = H.z ↔ h = 1 := by simp
  simp only [delta, h₁, h₂, neg_sub]

def r : Aff ℤ := ⟨1, delta, delta_odd⟩
def a : Aff ℤ := sectionHom H.t
def b : Aff ℤ := sectionHom H.i
def s : Aff ℤ := sectionHom H.z

lemma ab : word a b = s := by rw [a, b, ← map_word, sample]; rfl

def p : Aff ℤ := word (MulAut.conj r a) (MulAut.conj r b) * word a b

lemma p_eq : p = r * s * r⁻¹ * s := by
  have he : MulAut.conj r (word a b) = word (MulAut.conj r a) (MulAut.conj r b) :=
    map_word (MulAut.conj r).toMonoidHom a b
  rw [p, ← he, ab]
  rfl

lemma p_lin : p.lin = 1 := by
  rw [p_eq]
  rfl

lemma p_coord : p.vec 1 = 2 := by
  rw [p_eq]
  decide +kernel

lemma pow_coord (n : ℕ) : (p ^ n).vec 1 = 2 * (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', vec_mul, p_lin, inv_one, one_mul, ih, p_coord, Nat.cast_succ]
    ring

lemma infinite_order : orderOf p = 0 := by
  have e := pow_coord (orderOf p)
  rw [pow_orderOf_eq_one, vec_one] at e
  omega

end Aff
end K15104
