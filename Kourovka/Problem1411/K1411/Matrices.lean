import K1411.Basic

noncomputable section
namespace K1411
open Polynomial Matrix

private def liftMat {A : Type} [CommRing A] (x z : A) : SL₂ A :=
  ⟨!![1 + x*z, z^3; x^3, 1 - x*z + x^2*z^2], by simp [det_fin_two]; ring⟩

private theorem map_liftMat {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (x z : A) :
    smap f (liftMat x z) = liftMat (f x) (f z) := by
  ext i j
  change f (liftMat x z i j) = _
  fin_cases i <;> fin_cases j <;> simp [liftMat]

private theorem map_lower {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (u : A) : smap f (lo u) = lo (f u) := by
  ext i j
  change f (lo u i j) = _
  fin_cases i <;> fin_cases j <;> simp [lo]

private theorem entry_mul {A : Type} [CommRing A] (a b : SL₂ A) (i j : Fin 2) :
    (a*b) i j = a i 0 * b 0 j + a i 1 * b 1 j := by
  change (a.1 * b.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem factor_liftMat {A : Type} [CommRing A] (x z c : A) (h : c*x = 1) :
    liftMat x z = up (c^2*z) * lo (x^3) * up (-(c^2*z) + c*z^2) := by
  ext i j
  simp only [entry_mul]
  fin_cases i <;> fin_cases j <;> simp [liftMat, up, lo]
  · linear_combination -x*z*(1+c*x) * h
  · linear_combination -(z^3 - c*z^2)*(1+c*x+(c*x)^2) * h
  · linear_combination (x*z*(1+c*x) - x^2*z^2) * h

private theorem correct_liftMat {A : Type} [CommRing A] (x : A) :
    liftMat x 0 * lo (-(x^3)) = 1 := by
  ext i j
  rw [entry_mul]
  fin_cases i <;> fin_cases j <;> simp [liftMat, lo]

theorem get_matrix (n : ℕ) : ∃ (m : G) (b : P), b ∈ consts ∧
    emb m = up (mark n) * b * up (tilt n) ∧ ∃ r : R, m * lo r ∈ spec.ker := by
  let x := algebraMap D K (X : D)
  have hx : x ≠ 0 := by
    exact (map_ne_zero_iff (algebraMap D K) (IsFractionRing.injective D K)).mpr X_ne_zero
  refine ⟨liftMat (C (X : D)) ((X : R)^(n+1)), lo ((C x)^3), ?_, ?_, ?_⟩
  · refine ⟨lo (x^3), ?_⟩
    rw [map_lower, map_pow]
  · unfold emb
    rw [map_liftMat, map_pow, coe_mapRingHom, map_C, map_X]
    apply factor_liftMat (C x) (X^(n+1)) (C x⁻¹)
    rw [← map_mul, inv_mul_cancel₀ hx, map_one]
  · refine ⟨-((C (X : D) : R)^3), ?_⟩
    rw [MonoidHom.mem_ker, map_mul]
    unfold spec
    rw [map_liftMat, map_lower, map_neg, map_pow, map_pow]
    simp only [coe_evalRingHom, eval_X, zero_pow (Nat.succ_ne_zero n)]
    exact correct_liftMat _

end K1411
