import K1939.Defs
set_option autoImplicit false
open scoped commutatorElement
open Subgroup SemidirectProduct
namespace K1939
section
variable {G : Type} [Group G] {H A D : Subgroup G}

lemma prod_fixes (s : Slice H A D) {x y : G} (hx : x ∈ H)
    (a : Fixes A D x) (b : Fixes A D y) : Fixes A D (x*y) := by
  intro u hu
  rw [commutatorElement_mul_left_eq_conj_mul]
  exact D.mul_mem (le_normalizer_iff.mp s.nd _ hx _ (b u hu)) (a u hu)

lemma pow_fixes (s : Slice H A D) {x : G} (hx : x ∈ H)
    (a : Fixes A D x) (n : ℕ) : Fixes A D (x^n) := by
  induction n with
  | zero => intro u hu; simp [commutatorElement_def]
  | succ n ih => rw [pow_succ']; exact prod_fixes s hx a ih

lemma pow5_fixes (s : Slice H A D) (p : Pattern H A D) {x : G} (hx : x ∈ H)
    {n : ℕ} (h : x ^ (5^n) = 1) : Fixes A D x := by
  have key (y : G) (hy : y ∈ H) (a : Fixes A D (y^5)) : Fixes A D y := by
    have inv := p.fourth y⁻¹ (H.inv_mem hy)
    have z := prod_fixes s (H.pow_mem (H.inv_mem hy) 4) inv a
    rwa [inv_pow, show y ^ 5 = y ^ 4 * y from pow_succ _ 4, inv_mul_cancel_left] at z
  induction n generalizing x with
  | zero => simp only [pow_zero, pow_one] at h; subst x; intro u hu; simp [commutatorElement_def]
  | succ n ih =>
    rw [pow_succ', pow_mul] at h
    exact key x hx (ih (H.pow_mem hx 5) h)
end

theorem F_semidirect {N C : Type} [Group N] [Group C] [Finite N] [Finite C]
    (φ : C →* MulAut N) (hN : IsPGroup 5 N) (hC : IsPGroup 2 C)
    (pairs : ∀ x y : C, Commute x y ∨ x ^ 2 = 1 ∨ y ^ 2 = 1) : F (N ⋊[φ] C) := by
  constructor
  · intro p hp hd
    obtain ⟨i,hi⟩ := hN.exists_card_dvd_pow
    obtain ⟨j,hj⟩ := hC.exists_card_dvd_pow
    rw [Nat.card_congr (equivProd (φ := φ)), Nat.card_prod] at hd
    rcases hp.dvd_mul.mp hd with hn | hc
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
        (hp.dvd_of_dvd_pow (hn.trans hi)))
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp
        (hp.dvd_of_dvd_pow (hc.trans hj)))
  intro H A D s p x hx y hy
  let f : (N ⋊[φ] C) →* C := rightHom
  have kill (z : N ⋊[φ] C) (hz : z ∈ H) (hf : f z = 1) : Fixes A D z := by
    change z ∈ (rightHom : (N ⋊[φ] C) →* C).ker at hf
    rw [← range_inl_eq_ker_rightHom] at hf
    obtain ⟨w,rfl⟩ := hf
    obtain ⟨n,hn⟩ := hN w
    exact pow5_fixes s p hz (n := n) (by rw [← map_pow, hn, map_one])
  have hm : ⁅x,y⁆ ∈ H := H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy)
  rcases p.pairs x hx y hy with h | ⟨ha,hb⟩
  · exact h
  rcases pairs (f x) (f y) with hc | he | he
  · exact kill _ hm (by rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]; exact hc)
  · have a := prod_fixes s (H.mul_mem hm (H.inv_mem (H.pow_mem hx 2))) ha
      (kill _ (H.pow_mem hx 2) (by rw [map_pow, he]))
    simpa only [inv_mul_cancel_right] using a
  · have a := prod_fixes s (H.mul_mem hm (H.inv_mem (H.pow_mem hy 2))) hb
      (kill _ (H.pow_mem hy 2) (by rw [map_pow, he]))
    simpa only [inv_mul_cancel_right] using a
end K1939
