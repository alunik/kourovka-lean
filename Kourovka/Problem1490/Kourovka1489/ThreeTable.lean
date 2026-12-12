import Kourovka1489.ThreeRows

/-!
# Degree-five linear forms and exclusion of root pairs
-/

namespace Kourovka1489.Three
open Actions Weights

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
variable {u v : L} {G H I J : Gap F L u v} {W : ℕ → Submodule F L}

private def project (u v : L) (a b : F) (q : L →ₗ[F] F) : L →ₗ[F] F where
  toFun z := q (a • ⁅z,u⁆ - b • ⁅z,v⁆)
  map_add' z w := by simp only [add_lie,smul_add,map_sub,map_add]; abel
  map_smul' c z := by
    simp only [RingHom.id_apply,smul_lie,map_sub,map_smul,smul_eq_mul]
    ring

theorem Good.coordinates (h : Good I) : ∃ fa fb : L →ₗ[F] F,
    fa ⁅I.h,u⁆ = 1 ∧ fa ⁅I.h,v⁆ = 0 ∧ fb ⁅I.h,u⁆ = 0 ∧ fb ⁅I.h,v⁆ = 1 := by
  obtain ⟨q,hq⟩ := Module.Projective.exists_dual_eq_one F (smul_ne_zero h.det h.e)
  refine ⟨project u v I.d I.c q, project v u I.a I.b q, ?_,?_,?_,?_⟩
  · change q (I.d • ⁅⁅I.h,u⁆,u⁆ - I.c • ⁅⁅I.h,u⁆,v⁆) = 1
    rw [I.huu,I.huv,smul_smul,smul_smul,← sub_smul,mul_comm I.d,mul_comm I.c]
    exact hq
  · change q (I.d • ⁅⁅I.h,v⁆,u⁆ - I.c • ⁅⁅I.h,v⁆,v⁆) = 0
    rw [I.hvu,I.hvv,smul_smul,smul_smul,mul_comm I.d,sub_self,map_zero]
  · change q (I.a • ⁅⁅I.h,u⁆,v⁆ - I.b • ⁅⁅I.h,u⁆,u⁆) = 0
    rw [I.huv,I.huu,smul_smul,smul_smul,mul_comm I.b,sub_self,map_zero]
  · change q (I.a • ⁅⁅I.h,v⁆,v⁆ - I.b • ⁅⁅I.h,v⁆,u⁆) = 1
    rw [I.hvv,I.hvu,smul_smul,smul_smul,← sub_smul]
    exact hq

private def test (V : Submodule F L) (z : L) (q : L →ₗ[F] F) (c : F) : V →ₗ[F] F where
  toFun w := q ⁅z,(w:L)⁆ / c
  map_add' w y := by simp [add_div]
  map_smul' d w := by simp [mul_div_assoc]

private theorem test_apply (V : Submodule F L) (z : L) (q : L →ₗ[F] F)
    (c : F) (w : V) : test V z q c w = q ⁅z,(w:L)⁆ / c := rfl

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 800000 in
theorem Pair.table (D : Pair G H) (h : Homogeneous W) (hu : u ∈ W 1) (hv : v ∈ W 1)
    (hG : Good G) (hH : Good H) (hI : Good I) (hl : H.nextH = I.h)
    (hs : wordS u v ∈ W 5) :
    Nonempty (RootTable F (W 5) (G.b/G.c) (H.b/H.c) ⟨wordS u v,hs⟩) := by
  have gc : G.c ≠ 0 := by
    intro hc
    exact hG.det (by simp [Gap.det,D.gd,hc])
  have hc : H.c ≠ 0 := by
    intro hx
    exact hH.det (by simp [Gap.det,D.hd,hx])
  have gr := hG.r_ne D.gs
  have hr := hH.r_ne D.hs
  obtain ⟨fa,fb,haa,hab,hba,hbb⟩ := hI.coordinates
  obtain ⟨fh,hh⟩ := Module.Projective.exists_dual_eq_one F hI.h_ne
  obtain ⟨fe,he⟩ := Module.Projective.exists_dual_eq_one F hH.e
  have hp : wordP u v ∈ W 5 := h (h (h (h hv hu) hu) hu) hu
  have hx : wordU u v ∈ W 5 := h (h (h (h hv hu) hv) hu) hu
  have hy : wordV u v ∈ W 5 := h (h (h (h hv hu) hu) hu) hv
  refine ⟨{
    P := ⟨_,hp⟩
    U := ⟨_,hx⟩
    W := ⟨_,hy⟩
    atB := test _ ⁅G.h,v⁆ fh (G.c*G.r*H.c*H.r)
    atEA := test _ G.e fa (G.r*H.c*H.r)
    atH := test _ G.h fe (G.c*G.r*H.c)
    atA := test _ ⁅G.h,u⁆ fh (G.c*G.r*H.c*H.r)
    atEB := test _ G.e fb (G.r*H.c*H.r)
    bP := ?_
    eaP := ?_
    bU := ?_
    eaU := ?_
    bW := ?_
    eaW := ?_
    bS := ?_
    eaS := ?_
    aS := ?_
    hU := ?_
    aU := ?_
    ebU := ?_
    hW := ?_
    aW := ?_
    ebW := ?_
  }⟩
  all_goals
    simp only [test_apply,D.bP,D.eP,D.bU,D.eU,D.bV,D.eV,D.bS,D.eS,D.aS,D.hU,D.aU,
      D.hV,D.aV,hl,map_add,map_smul,map_zero,haa,hab,hba,hbb,he,hh,smul_eq_mul,
      mul_zero,mul_one,zero_div,add_zero]
  all_goals field_simp

theorem pair_forced [Module.Finite F (W 5)] (h : Homogeneous W)
    (hu : u ∈ W 1) (hv : v ∈ W 1) (h₅ : Module.finrank F (W 5) ≤ 2)
    (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0) (hf : (5:F) ≠ 0)
    (hG : Good G) (hH : Good H) (hI : Good I)
    (hl : G.nextH = H.h) (hl' : H.nextH = I.h) (hg : G.s = 0) (hh : H.s = 0)
    (hq : ⁅⁅⁅v,u⁆,v⁆,v⁆ = 0) :
    wordS u v = 0 ∧ H.b/H.c = -1 ∧ 3*(G.b/G.c) = 1 := by
  have hs : wordS u v ∈ W 5 := h (h hv hu) (h (h hv hu) hv)
  obtain ⟨gd,gb,gc⟩ := root_values h₃ hG hH hl hq
  obtain ⟨hd,_,hc⟩ := root_values h₃ hH hI hl' hq
  have D : Pair G H := ⟨hl,gd,hd,hg,hh⟩
  obtain ⟨T⟩ := D.table h hu hv hG hH hI hl' hs
  have hn : H.b/H.c ≠ 1 := fun he => hH.skew ((div_eq_one_iff_eq hc).mp he).symm
  obtain ⟨hz,ht,hb⟩ := T.forced h₅ h₂ h₃ hf (div_ne_zero gb gc) hn
  exact ⟨congrArg (fun w : W 5 => (w:L)) hz,ht,hb⟩

theorem no_pair [Module.Finite F (W 4)] [Module.Finite F (W 5)] (h : Homogeneous W)
    (hu : u ∈ W 1) (hv : v ∈ W 1) (h₄ : Module.finrank F (W 4) ≤ 2)
    (h₅ : Module.finrank F (W 5) ≤ 2)
    (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0) (hf : (5:F) ≠ 0)
    (hG : Good G) (hH : Good H) (hI : Good I) (hJ : Good J)
    (hl : G.nextH = H.h) (hl' : H.nextH = I.h) (hl'' : I.nextH = J.h)
    (hg : G.s = 0) (hh : H.s = 0) : False := by
  have hq := same_kernel h hu hv h₄ h₂ hG hH hI hl hl' hg hh
  obtain ⟨hz,hm,_⟩ := pair_forced h hu hv h₅ h₂ h₃ hf hG hH hI hl hl' hg hh hq
  have hi : I.s = 0 := by
    by_contra hn
    exact nonroot_S h₂ h₃ hI hJ hl'' hq hn hz
  obtain ⟨_,_,hm'⟩ := pair_forced h hu hv h₅ h₂ h₃ hf hH hI hJ hl' hl'' hh hi hq
  apply mul_ne_zero h₂ h₂
  linear_combination 3*hm - hm'

end Kourovka1489.Three
