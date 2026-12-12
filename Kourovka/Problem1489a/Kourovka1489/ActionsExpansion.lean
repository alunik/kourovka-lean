import Mathlib
import Kourovka1489.Actions

namespace Kourovka1489.Actions

section Expansion

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]

/-- Applying a right commutator of two actions. -/
theorem right_commutator (z h x : L) :
    ⁅z,⁅h,x⁆⁆ = ⁅⁅z,h⁆,x⁆ - ⁅⁅z,x⁆,h⁆ := by
  rw [leibniz_lie, sub_eq_add_neg, lie_skew]

/-- Lowest-weight brackets used to construct the two action rows, before
taking R=[[H,X],X] and K=[F,d]. Uppercase letters in the word names
refer to the given Lie elements, and the indices are the two successive
doubles. -/
structure DegreeActions (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    (D C s t : F) where
  X : L
  H : L
  d : L
  f : L
  ai : L
  bi : L
  ui : L
  vi : L
  ei : L
  aj : L
  bj : L
  uj : L
  vj : L
  ej : L
  aiX : ⁅ai,X⁆ = 0
  uiX : ⁅ui,X⁆ = ai
  viX : ⁅vi,X⁆ = ui
  bjX : ⁅bj,X⁆ = t • ej
  aiH : ⁅ai,H⁆ = (2:F) • bj
  uiH : ⁅ui,H⁆ = 0
  viH : ⁅vi,H⁆ = 0
  aiF : ⁅ai,f⁆ = aj
  uiF : ⁅ui,f⁆ = (s-(D-1)) • uj
  viF : ⁅vi,f⁆ = (C-(D-1)*s) • vj
  eiF : ⁅ei,f⁆ = (1-(D-1)*t) • ej
  eiXF : ⁅⁅ei,X⁆,f⁆ = (C*t-(D-1)) • ⁅ej,X⁆
  biF : ⁅bi,f⁆ = s • bj
  aid : ⁅ai,d⁆ = ⁅ei,X⁆
  uid : ⁅ui,d⁆ = (s-1) • ei
  vid : ⁅vi,d⁆ = -bi
  ajd : ⁅aj,d⁆ = ⁅ej,X⁆
  ujd : ⁅uj,d⁆ = (t-1) • ej
  vjd : ⁅vj,d⁆ = -bj

namespace DegreeActions

variable {D C s t : F} (B : DegreeActions F L D C s t)

def rowR : L := ⁅⁅B.H,B.X⁆,B.X⁆
def rowK : L := ⁅B.f,B.d⁆

theorem aiHX : ⁅B.ai,⁅B.H,B.X⁆⁆ = (2*t) • B.ej := by
  rw [right_commutator, B.aiH, B.aiX, smul_lie, B.bjX, zero_lie, sub_zero, smul_smul]

theorem uiHX : ⁅B.ui,⁅B.H,B.X⁆⁆ = -((2:F) • B.bj) := by
  rw [right_commutator, B.uiH, B.uiX, zero_lie, B.aiH, zero_sub]

theorem viHX : ⁅B.vi,⁅B.H,B.X⁆⁆ = 0 := by
  rw [right_commutator, B.viH, B.viX, zero_lie, B.uiH, sub_zero]

theorem aiR : ⁅B.ai,B.rowR⁆ = (2*t) • ⁅B.ej,B.X⁆ := by
  rw [rowR, right_commutator, B.aiHX, B.aiX, zero_lie, sub_zero, smul_lie]

theorem uiR : ⁅B.ui,B.rowR⁆ = (-4*t) • B.ej := by
  rw [rowR, right_commutator, B.uiHX, B.uiX, B.aiHX, neg_lie, smul_lie,
    B.bjX, smul_smul, ← neg_smul, ← sub_smul]
  congr 1
  ring

theorem viR : ⁅B.vi,B.rowR⁆ = (2:F) • B.bj := by
  rw [rowR, right_commutator, B.viHX, B.viX, B.uiHX, zero_lie, zero_sub, neg_neg]

theorem aiK : ⁅B.ai,B.rowK⁆ = (D-C*t) • ⁅B.ej,B.X⁆ := by
  rw [rowK, right_commutator, B.aiF, B.ajd, B.aid, B.eiXF]
  rw [show D-C*t = 1-(C*t-(D-1)) by ring, sub_smul (1:F), one_smul]

theorem uiK : ⁅B.ui,B.rowK⁆ = (D*s*t+D-2*s-2*(D-1)*t) • B.ej := by
  rw [rowK, right_commutator, B.uiF, B.uid, smul_lie, smul_lie, B.ujd,
    B.eiF, smul_smul, smul_smul, ← sub_smul]
  congr 1
  ring

theorem viK : ⁅B.vi,B.rowK⁆ = (D*s-C) • B.bj := by
  rw [rowK, right_commutator, B.viF, B.vid, smul_lie, B.vjd, neg_lie, B.biF,
    smul_neg, ← neg_smul, ← neg_smul, ← sub_smul]
  congr 1
  ring

/-- A coordinate evaluation of a right action on a homogeneous subspace. -/
def evaluate (W : Submodule F L) (a : L) (coord : L →ₗ[F] F) : W →ₗ[F] F where
  toFun x := coord ⁅a, (x : L)⁆
  map_add' x y := by simp
  map_smul' b x := by simp

@[simp] theorem evaluate_apply (W : Submodule F L) (a : L) (coord : L →ₗ[F] F) (x : W) :
    evaluate W a coord x = coord ⁅a,(x : L)⁆ := rfl

/-- Construct the action table from the individual brackets. -/
def toTable (W : Submodule F L)
    (hr : B.rowR ∈ W) (hk : B.rowK ∈ W)
    (low : W →ₗ[F] F) (first : W)
    (hfirst : low first ≠ 0) (hlr : low ⟨B.rowR, hr⟩ = 0)
    (hlk : low ⟨B.rowK,hk⟩ = 0)
    (aCoord uCoord vCoord : L →ₗ[F] F)
    (ha : aCoord ⁅B.ej,B.X⁆ = 1) (hu : uCoord B.ej = 1)
    (hv : vCoord B.bj = 1) : DegreeTable F W D C s t where
  low := low
  atA := evaluate W B.ai aCoord
  atU := evaluate W B.ui uCoord
  atV := evaluate W B.vi vCoord
  first := first
  R := ⟨B.rowR,hr⟩
  K := ⟨B.rowK,hk⟩
  low_first := hfirst
  low_R := hlr
  low_K := hlk
  R_a := by simp only [evaluate_apply, B.aiR, map_smul, ha, smul_eq_mul, mul_one]
  R_u := by simp only [evaluate_apply, B.uiR, map_smul, hu, smul_eq_mul, mul_one]
  R_v := by simp only [evaluate_apply, B.viR, map_smul, hv, smul_eq_mul, mul_one]
  K_a := by simp only [evaluate_apply, B.aiK, map_smul, ha, smul_eq_mul, mul_one]
  K_u := by simp only [evaluate_apply, B.uiK, map_smul, hu, smul_eq_mul, mul_one]
  K_v := by simp only [evaluate_apply, B.viK, map_smul, hv, smul_eq_mul, mul_one]

end DegreeActions

end Expansion

section Iteration

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]

theorem chain_add (d x : L) (m n : ℕ) :
    chain d x (m+n) = chain d (chain d x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, chain, ih, chain]

theorem chain_zero (d : L) (m : ℕ) : chain d 0 m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [chain, ih, zero_lie]

/-- The three-step recurrence advances two gaps at a time. -/
theorem chain_ne_of_triples {d : L} {e : ℕ → L} {N : ℕ}
    (he : ∀ i ≤ N, e i ≠ 0)
    (hstep : ∀ i, i+2 ≤ N → ∃ a : F, a ≠ 0 ∧ chain d (e i) 3 = a • e (i+2))
    (m i n : ℕ) (hi : i+2*m ≤ N) (hn : n ≤ 3*m) :
    chain d (e i) n ≠ 0 := by
  have h : ∀ k j : ℕ, j+2*k ≤ N → chain d (e j) (3*k) ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro j hj
      exact he j (by omega)
    | succ k ih =>
      intro j hj
      obtain ⟨a,ha,hc⟩ := hstep j (by omega)
      rw [show 3*(k+1)=3+3*k by omega, chain_add, hc, chain_smul]
      exact smul_ne_zero ha (ih (j+2) (by omega))
  intro hz
  apply h m i hi
  rw [← Nat.add_sub_of_le hn, chain_add, hz, chain_zero]

/-- The two successive gap witnesses can be tested at every odd degree
permitted by the length of the run. -/
theorem run_odd_width {u v w w' d : L} {a b c f : F} {m n N : ℕ}
    {e : ℕ → L} (W : Submodule F L) [Module.Finite F W]
    (he : ∀ i ≤ N, e i ≠ 0)
    (hstep : ∀ i, i+2 ≤ N → ∃ r : F, r ≠ 0 ∧ chain d (e i) 3 = r • e (i+2))
    (hi : 1+2*m ≤ N) (hn : n ≤ 3*m)
    (hw : ⁅w,d⁆ = 0) (hw' : ⁅w',d⁆ = 0)
    (hu : ⁅w,u⁆ = a • e 0) (hv : ⁅w,v⁆ = b • e 0)
    (hu' : ⁅w',u⁆ = c • e 1) (hv' : ⁅w',v⁆ = f • e 1)
    (hdet : a*f-b*c ≠ 0)
    (hU : chain d u n ∈ W) (hV : chain d v n ∈ W) :
    2 ≤ Module.finrank F W :=
  odd_width W hw hw' hu hv hu' hv' hdet
    (chain_ne_of_triples he hstep m 0 n (by omega) hn)
    (chain_ne_of_triples he hstep m 1 n hi hn) hU hV

end Iteration

section Determinants

variable {F : Type*} [Field F]

/-- Two different nonzero projective slopes give a nonsingular test,
in the normalization that clears the four denominators. -/
theorem slope_test_det {l k m a b c f : F} (h₃ : (3:F) ≠ 0)
    (hl : l ≠ 0) (hk : k ≠ 0) (hne : k ≠ m)
    (ha : 2*a = -3*l) (hb : 2*b = 3*k*l)
    (hc : 2*c = -3*k) (hf : 2*f = 3*m*k) : a*f-b*c ≠ 0 := by
  intro hz
  have h : 3*3*l*k*(k-m) = 0 := by
    calc
      _ = (2*a)*(2*f)-(2*b)*(2*c) := by rw [ha,hb,hc,hf]; ring
      _ = 0 := by linear_combination 4 * hz
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₃ h₃) hl) hk)
    (sub_ne_zero.mpr hne) h

/-- A root gap and a nonroot gap give independent witness rows. -/
theorem alternating_test_det {b c : F} (hb : b ≠ 0) :
    1*b-0*(b*c) ≠ 0 ∧ (b*c)*0-b*1 ≠ 0 := by
  simp [hb]

end Determinants

end Kourovka1489.Actions
