import Kourovka1489.ThreeBasic

/-!
# The two adjacent kernel lines and the degree-four relation

After a change of generators the previous transition kills v. For different
kernel lines the next transition kills u. For equal lines both kill v.
-/

namespace Kourovka1489.Three
open Actions Weights

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L] {u v : L}
variable {G H I : Gap F L u v} {r s t : F} {W : ℕ → Submodule F L}

theorem start_eq (hH : Good H) (hl : G.nextH = H.h) (hq : quad u v r s t = 0) :
    r*((G.c-3*G.b)*G.r+3*G.a*G.s) + s*(2*G.c*G.s-G.d*G.r) + t*G.d*G.s = 0 ∧
    -r*G.a*G.r + s*(G.a*G.s-2*G.b*G.r) + t*((3*G.c-G.b)*G.s-3*G.d*G.r) = 0 := by
  apply hH.independent
  calc
    _ = ⁅G.h,quad u v r s t⁆ := by
      simp only [quad,lie_add,lie_smul,right_commutator,sub_lie,smul_lie,
        G.huu,G.huv,G.hvu,G.hvv,G.eu,G.ev,hl]
      module
    _ = 0 := by rw [hq,lie_zero]

theorem scalar_zero {a : F} {x : L} (hx : x ≠ 0) (he : a • x = 0) : a = 0 :=
  (smul_eq_zero.mp he).resolve_right hx

theorem finish_eval (hH : Good H) (hl : G.nextH = H.h) (h₀ : G.s = 0)
    (hᵣ : G.r ≠ 0) (hq : quad u v r s t = 0) {z : L} {x y : F}
    (hx : ⁅z,u⁆ = x • G.e) (hy : ⁅z,v⁆ = y • G.e) :
    y*(r*H.a + 2*s*H.c + 3*t*H.d) + x*(r*(3*H.c-H.b) + s*H.d) = 0 := by
  apply mul_left_cancel₀ hᵣ
  rw [mul_zero]
  apply scalar_zero hH.e
  calc
    _ = ⁅z,quad u v r s t⁆ := by
      simp only [quad,lie_add,lie_smul,right_commutator,sub_lie,smul_lie,
        hx,hy,G.eu,G.ev,h₀,zero_smul,zero_lie,hl,H.huu,H.huv,H.hvu,H.hvv]
      module
    _ = 0 := by rw [hq,lie_zero]

theorem finish_eq (hG : Good G) (hH : Good H) (hl : G.nextH = H.h)
    (h₀ : G.s = 0) (hq : quad u v r s t = 0) :
    r*(3*H.c-H.b) + s*H.d = 0 ∧ r*H.a + 2*s*H.c + 3*t*H.d = 0 := by
  let a := r*H.a + 2*s*H.c + 3*t*H.d
  let b := r*(3*H.c-H.b) + s*H.d
  have h₁ : G.b*a+G.a*b = 0 := finish_eval hH hl h₀ (hG.r_ne h₀) hq G.huu G.huv
  have h₂ : G.d*a+G.c*b = 0 := finish_eval hH hl h₀ (hG.r_ne h₀) hq G.hvu G.hvv
  change b = 0 ∧ a = 0
  constructor
  · apply mul_left_cancel₀ hG.det
    unfold Gap.det
    linear_combination G.d * h₁ - G.b * h₂
  · apply mul_left_cancel₀ hG.det
    unfold Gap.det
    linear_combination G.a * h₂ - G.c * h₁

/-- With coincident kernels the relation has to be the square of
the common kernel vector. -/
theorem same_kernel [Module.Finite F (W 4)] (h : Homogeneous W)
    (hu : u ∈ W 1) (hv : v ∈ W 1) (h₄ : Module.finrank F (W 4) ≤ 2)
    (h₂ : (2:F) ≠ 0) (hG : Good G) (hH : Good H) (hI : Good I)
    (hl : G.nextH = H.h) (hl' : H.nextH = I.h) (hg : G.s = 0) (hh : H.s = 0) :
    ⁅⁅⁅v,u⁆,v⁆,v⁆ = 0 := by
  obtain ⟨r,s,t,hn,hq⟩ := quad_exists h hu hv h₄
  obtain ⟨f₁,f₂⟩ := finish_eq hG hH hl hg hq
  obtain ⟨e₁,e₂⟩ := start_eq hI hl' hq
  rw [hh] at e₁ e₂
  have hᵣ := hH.r_ne hh
  have hs : s = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hᵣ h₂) (sub_ne_zero.mpr hH.skew))
    linear_combination H.r * f₂ + e₂
  rw [hs] at e₁ f₁
  have hr : r = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hᵣ h₂) h₂)
      (sub_ne_zero.mpr hH.skew))
    linear_combination H.r * f₁ + e₁
  have ht : t ≠ 0 := fun ht => hn ⟨hr,hs,ht⟩
  rw [quad, hr, hs, zero_smul, zero_smul, zero_add, zero_add] at hq
  exact (smul_eq_zero.mp hq).resolve_left ht

/-- With distinct kernels, the middle cross-entry cannot vanish. -/
theorem different_kernel [Module.Finite F (W 4)] (h : Homogeneous W)
    (hu : u ∈ W 1) (hv : v ∈ W 1) (h₄ : Module.finrank F (W 4) ≤ 2)
    (h₂ : (2:F) ≠ 0) (hG : Good G) (hH : Good H) (hI : Good I)
    (hl : G.nextH = H.h) (hl' : H.nextH = I.h) (hg : G.s = 0) (hh : H.r = 0) :
    H.c ≠ 0 := by
  obtain ⟨r,s,t,hn,hq⟩ := quad_exists h hu hv h₄
  obtain ⟨f₁,f₂⟩ := finish_eq hG hH hl hg hq
  obtain ⟨e₁,_⟩ := start_eq hI hl' hq
  intro hc
  rw [hh,hc] at e₁
  rw [hc] at f₁ f₂
  have hd := hH.det
  rw [Gap.det, hc, mul_zero, sub_zero] at hd
  have ha := left_ne_zero_of_mul hd
  have hb := right_ne_zero_of_mul hd
  have hₛ := hH.s_ne hh
  have hr : r = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hₛ h₂)
      (mul_ne_zero h₂ h₂)) ha)
    linear_combination 3 * e₁ - H.s * f₂
  have ht : t = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hₛ hb)
    linear_combination e₁ - 3*H.a*H.s*hr
  have hs : s = 0 := by
    apply mul_left_cancel₀ hb
    linear_combination f₁ + H.b*hr
  exact hn ⟨hr,hs,ht⟩

/-- The coordinate-free turn controls two successive applications of [v,u]. -/
theorem turn_of_lineDet [Module.Finite F (W 4)] (h : Homogeneous W)
    (hu : u ∈ W 1) (hv : v ∈ W 1) (h₄ : Module.finrank F (W 4) ≤ 2)
    (h₂ : (2:F) ≠ 0) (hG : Good G) (hH : Good H) (hI : Good I)
    (hl : G.nextH = H.h) (hl' : H.nextH = I.h) (hne : G.lineDet H ≠ 0) :
    G.turn H ≠ 0 := by
  have hd : (-H.s)*G.r-H.r*(-G.s) ≠ 0 := by
    rw [show (-H.s)*G.r-H.r*(-G.s) = -G.lineDet H by unfold Gap.lineDet; ring]
    exact neg_ne_zero.mpr hne
  have hx := (W 1).add_mem ((W 1).smul_mem (-H.s) hu) ((W 1).smul_mem H.r hv)
  have hy := (W 1).add_mem ((W 1).smul_mem (-G.s) hu) ((W 1).smul_mem G.r hv)
  have hc := different_kernel h hx hy h₄ h₂ (hG.change hd) (hH.change hd)
    (hI.change hd) hl hl' (by change -G.s*G.r+G.r*G.s = 0; ring)
    (by change -H.s*H.r+H.r*H.s = 0; ring)
  have e : (changePair H (-H.s) H.r (-G.s) G.r).c = -G.turn H := by
    simp only [changePair, Gap.turn]
    ring
  rw [e] at hc
  exact neg_ne_zero.mp hc

end Kourovka1489.Three
