import Kourovka1489.ThreeQuad

/-!
# A repeated quadratic factor

When [v,u,v,v] vanishes, every gap has d = 0. A gap with nonzero
transition on v detects the degree-five element S.
-/

namespace Kourovka1489.Three
open Actions Weights

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
variable {u v : L} {G H : Gap F L u v}

def wordS (u v : L) := ⁅⁅v,u⁆,⁅⁅v,u⁆,v⁆⁆
def wordP (u v : L) := ⁅⁅⁅⁅v,u⁆,u⁆,u⁆,u⁆
def wordU (u v : L) := ⁅⁅⁅⁅v,u⁆,v⁆,u⁆,u⁆
def wordV (u v : L) := ⁅⁅⁅⁅v,u⁆,u⁆,u⁆,v⁆

theorem root_values (h₃ : (3:F) ≠ 0)
    (hG : Good G) (hH : Good H) (hl : G.nextH = H.h)
    (hq : ⁅⁅⁅v,u⁆,v⁆,v⁆ = 0) : G.d = 0 ∧ G.b ≠ 0 ∧ G.c ≠ 0 := by
  have he : quad u v (0:F) 0 1 = 0 := by rw [quad,hq,zero_smul,zero_smul,one_smul,zero_add,zero_add]
  obtain ⟨ha,hb⟩ := start_eq hH hl he
  have hd : G.d = 0 := by
    rcases eq_or_ne G.s 0 with hs | hs
    · have he' : 3*G.r*G.d = 0 := by
        rw [hs] at hb
        linear_combination -hb
      exact (mul_eq_zero.mp he').resolve_left (mul_ne_zero h₃ (hG.r_ne hs))
    · have he' : G.d*G.s = 0 := by simpa using ha
      exact (mul_eq_zero.mp he').resolve_right hs
  have hn := hG.det
  rw [Gap.det, hd, mul_zero, zero_sub, neg_ne_zero] at hn
  exact ⟨hd,left_ne_zero_of_mul hn,right_ne_zero_of_mul hn⟩

theorem root_test (hG : Good G) (hH : Good H) (hl : G.nextH = H.h)
    (hs : G.s ≠ 0) (hgd : G.d = 0)
    (hq : ⁅⁅⁅v,u⁆,v⁆,v⁆ = 0) : G.b = 3*G.c ∧ H.c = 3*H.b ∧ H.d = 0 := by
  have he : quad u v (0:F) 0 1 = 0 := by rw [quad,hq,zero_smul,zero_smul,one_smul,zero_add,zero_add]
  have hb := (start_eq hH hl he).2
  rw [hgd] at hb
  have he₁ : G.b = 3*G.c := by
    apply mul_right_cancel₀ hs
    linear_combination -hb
  have test (z : L) (x y : F) (hx : ⁅z,u⁆ = x • G.e) (hy : ⁅z,v⁆ = y • G.e) :
      y*(G.s*(H.c-3*H.b)+3*G.r*H.d)-x*G.s*H.d = 0 := by
    apply scalar_zero hH.e
    calc
      _ = ⁅z,⁅⁅⁅v,u⁆,v⁆,v⁆⁆ := by
        simp only [right_commutator,sub_lie,smul_lie,hx,hy,G.eu,G.ev,hl,
          H.huv,H.hvu,H.hvv]
        module
      _ = 0 := by rw [hq,lie_zero]
  have h₁ := test _ _ _ G.huu G.huv
  have h₂ := test _ _ _ G.hvu G.hvv
  have hd : H.d = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hG.det hs)
    unfold Gap.det
    linear_combination G.b * h₂ - G.d * h₁
  rw [hd] at h₁ h₂
  refine ⟨he₁,?_,hd⟩
  apply mul_left_cancel₀ (mul_ne_zero hG.det hs)
  unfold Gap.det
  linear_combination G.a * h₂ - G.c * h₁

theorem nonroot_S (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)
    (hG : Good G) (hH : Good H) (hl : G.nextH = H.h)
    (hq : ⁅⁅⁅v,u⁆,v⁆,v⁆ = 0) (hs : G.s ≠ 0) : wordS u v ≠ 0 := by
  obtain ⟨hd,_,hc⟩ := root_values h₃ hG hH hl hq
  obtain ⟨hb,hc',hhd⟩ := root_test hG hH hl hs hd hq
  have hHdet := hH.det
  have hbn : H.b ≠ 0 := by
    intro hz
    apply hHdet
    simp [Gap.det,hhd,hz]
  intro hz
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ h₂) hc) hs) hbn
  apply scalar_zero hH.e
  calc
    _ = ⁅G.h,wordS u v⁆ := by
      rw [wordS,right_commutator]
      simp only [right_commutator,sub_lie,smul_lie,G.huv,G.hvu,G.hvv,
        G.eu,G.ev,hl,H.huv,H.hvu,H.hvv,hd,hhd,hb,hc',zero_smul,zero_lie]
      module
    _ = 0 := by rw [hz,lie_zero]

end Kourovka1489.Three
