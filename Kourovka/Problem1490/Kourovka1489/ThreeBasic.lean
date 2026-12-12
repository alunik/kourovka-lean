import Kourovka1489.ActionsGap
import Kourovka1489.WeightsRank

/-!
# Local data at a double separated by gaps of three

We work over the original field. Replacing the two generators by vectors
on the two kernel lines allows the calculation to avoid a splitting field.
-/

namespace Kourovka1489.Three

open Actions Weights

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
variable {u v : L} {W : ℕ → Submodule F L} {G H : Gap F L u v}

structure Good (G : Gap F L u v) : Prop where
  det : G.det ≠ 0
  skew : G.c ≠ G.b
  line : G.r ≠ 0 ∨ G.s ≠ 0
  e : G.e ≠ 0

theorem Good.independent (hG : Good G) {a b : F}
    (he : a • ⁅G.h,u⁆ + b • ⁅G.h,v⁆ = 0) : a = 0 ∧ b = 0 := by
  have hu : (a*G.a+b*G.c) • G.e = 0 := by
    simpa only [add_lie, smul_lie, G.huu,G.hvu,zero_lie,smul_smul,add_smul]
      using congrArg (fun x : L => ⁅x,u⁆) he
  have hv : (a*G.b+b*G.d) • G.e = 0 := by
    simpa only [add_lie, smul_lie, G.huv,G.hvv,zero_lie,smul_smul,add_smul]
      using congrArg (fun x : L => ⁅x,v⁆) he
  have hx := (smul_eq_zero.mp hu).resolve_right hG.e
  have hy := (smul_eq_zero.mp hv).resolve_right hG.e
  constructor
  · apply mul_left_cancel₀ hG.det
    unfold Gap.det
    linear_combination G.d * hx - G.c * hy
  · apply mul_left_cancel₀ hG.det
    unfold Gap.det
    linear_combination G.a * hy - G.b * hx

theorem Good.h_ne (hG : Good G) : G.h ≠ 0 := by
  intro h
  have he : (1:F) • ⁅G.h,u⁆ + (0:F) • ⁅G.h,v⁆ = 0 := by simp [h]
  exact one_ne_zero (hG.independent he).1

theorem Good.r_ne (hG : Good G) (hs : G.s = 0) : G.r ≠ 0 :=
  hG.line.resolve_right (not_not.mpr hs)

theorem Good.s_ne (hG : Good G) (hr : G.r = 0) : G.s ≠ 0 :=
  hG.line.resolve_left (not_not.mpr hr)

def changePair (G : Gap F L u v) (a b c d : F) :
    Gap F L (a • u + b • v) (c • u + d • v) where
  h := G.h
  e := G.e
  nextH := G.nextH
  a := a*a*G.a + a*b*G.b + b*a*G.c + b*b*G.d
  b := a*c*G.a + a*d*G.b + b*c*G.c + b*d*G.d
  c := c*a*G.a + c*b*G.b + d*a*G.c + d*b*G.d
  d := c*c*G.a + c*d*G.b + d*c*G.c + d*d*G.d
  r := a*G.r + b*G.s
  s := c*G.r + d*G.s
  huu := by
    simp only [lie_add, lie_smul, add_lie, smul_lie, G.huu,G.huv,G.hvu,G.hvv]
    module
  huv := by
    simp only [lie_add, lie_smul, add_lie, smul_lie, G.huu,G.huv,G.hvu,G.hvv]
    module
  hvu := by
    simp only [lie_add, lie_smul, add_lie, smul_lie, G.huu,G.huv,G.hvu,G.hvv]
    module
  hvv := by
    simp only [lie_add, lie_smul, add_lie, smul_lie, G.huu,G.huv,G.hvu,G.hvv]
    module
  eu := by rw [lie_add, lie_smul, lie_smul, G.eu, G.ev, smul_smul, smul_smul, add_smul]
  ev := by rw [lie_add, lie_smul, lie_smul, G.eu, G.ev, smul_smul, smul_smul, add_smul]

theorem Good.change (hG : Good G) {a b c d : F} (hd : a*d-b*c ≠ 0) :
    Good (changePair G a b c d) := by
  constructor
  · have he : (changePair G a b c d).det = (a*d-b*c)^2 * G.det := by
      simp only [Gap.det, changePair]
      ring
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ hd) hG.det
  · have he : (changePair G a b c d).c - (changePair G a b c d).b =
        (a*d-b*c)*(G.c-G.b) := by
      simp only [changePair]
      ring
    exact sub_ne_zero.mp (he.symm ▸ mul_ne_zero hd (sub_ne_zero.mpr hG.skew))
  · change a*G.r+b*G.s ≠ 0 ∨ c*G.r+d*G.s ≠ 0
    by_contra! hn
    rcases hG.line with hr | hs
    · apply hr
      apply mul_left_cancel₀ hd
      linear_combination d * hn.1 - b * hn.2
    · apply hs
      apply mul_left_cancel₀ hd
      linear_combination a * hn.2 - c * hn.1
  · exact hG.e

/-- The three degree-four words are dependent if degree four has rank at most two. -/
def quad (u v : L) (r s t : F) : L :=
  r • ⁅⁅⁅v,u⁆,u⁆,u⁆ + s • ⁅⁅⁅v,u⁆,u⁆,v⁆ + t • ⁅⁅⁅v,u⁆,v⁆,v⁆

theorem quad_exists [Module.Finite F (W 4)] (h : Homogeneous W)
    (hu : u ∈ W 1) (hv : v ∈ W 1) (h₄ : Module.finrank F (W 4) ≤ 2) :
    ∃ r s t : F, (¬ (r = 0 ∧ s = 0 ∧ t = 0)) ∧ quad u v r s t = 0 := by
  let A : W 4 := ⟨_, h (h (h hv hu) hu) hu⟩
  let B : W 4 := ⟨_, h (h (h hv hu) hu) hv⟩
  let C : W 4 := ⟨_, h (h (h hv hu) hv) hv⟩
  have hn : ¬ LinearIndependent F ![A,B,C] := by
    intro hi
    have hh : 3 ≤ Module.finrank F (W 4) := by simpa using hi.fintype_card_le_finrank
    omega
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  rw [Fin.sum_univ_succ, Fin.sum_univ_two] at hg
  refine ⟨g 0,g 1,g 2,?_,?_⟩
  · rintro ⟨h0,h1,h2⟩
    apply hi
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · rw [quad, add_assoc]
    exact congrArg (fun z : W 4 => (z:L)) hg

end Kourovka1489.Three
