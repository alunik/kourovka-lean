import Basic

set_option autoImplicit false
noncomputable section

namespace Conrad

variable {I : Type} {G : AddSubgroup (E I)}

/-- The graph constraints and the disjoint-perturbation identity force the
symmetric second difference to be homogeneous of degree two. -/
theorem graph_quadratic (T : J → V I →ₗ[ℚ] V I) (j : J)
    (F : ℤ → ℤ → G)
    (gr : ∀ s t, OnGraph T j s t (F s t).val)
    (rect : ∀ s t, F s t = F s 0 + F 0 t - F 0 0)
    (n : ℕ) :
    F (n : ℤ) 0 + F (-(n : ℤ)) 0 - 2 • F 0 0 =
      (n*n) • (F 1 0 + F (-1) 0 - 2 • F 0 0) := by
  classical
  choose z hz hv using gr
  have aux (s t : ℤ) : z s t = z s 0 + z 0 t - z 0 0 := by
    have hs := congrArg (fun x : G => x.val.2) (rect s t)
    change (F s t).val.2 = (F s 0).val.2 + (F 0 t).val.2 - (F 0 0).val.2 at hs
    rw [hz, hz, hz, hz] at hs
    simpa using congrArg (fun w : W I => w j) hs
  let c := T j (z 0 0) - T j (z 0 1)
  have affine (s : ℤ) : z s 0 = z 0 0 + s • c := by
    have hs := congrArg (fun x : G => x.val.1) (rect s 1)
    change (F s 1).val.1 = (F s 0).val.1 + (F 0 1).val.1 - (F 0 0).val.1 at hs
    rw [hv, hv, hv, hv, aux s 1] at hs
    simp only [one_smul, zero_smul, add_zero, zero_add, sub_zero, map_sub, map_add,
      smul_sub, smul_add] at hs
    dsimp [c]
    rw [smul_sub]
    linear_combination (norm := abel) hs
  have first (s : ℤ) : (F s 0).val.1 = s • T j (z 0 0) + s • s • T j c := by
    rw [hv, affine]
    simp only [map_add, map_zsmul, smul_add, zero_smul, add_zero]
  have second (s : ℤ) : (F s 0).val.2 =
      Finsupp.single j (z 0 0) + s • Finsupp.single j c := by
    rw [hz, affine, Finsupp.single_add, Finsupp.smul_single]
  have form (m : ℕ) :
      (F (m : ℤ) 0 + F (-(m : ℤ)) 0 - 2 • F 0 0).val =
        ((m*m) • (T j c + T j c), (0 : W I)) := by
    ext1
    · change (F (m : ℤ) 0).val.1 + (F (-(m : ℤ)) 0).val.1 - 2 • (F 0 0).val.1 = _
      rw [first, first, first]
      simp only [neg_smul, smul_neg, neg_neg, zero_smul, add_zero, smul_zero,
        natCast_zsmul, mul_smul, smul_add]
      abel
    · change (F (m : ℤ) 0).val.2 + (F (-(m : ℤ)) 0).val.2 - 2 • (F 0 0).val.2 = 0
      rw [second, second, second]
      simp only [zero_smul, add_zero, neg_smul, two_smul]
      abel
  apply Subtype.ext
  have hone : (F 1 0 + F (-1) 0 - 2 • F 0 0).val =
      (T j c + T j c, (0 : W I)) := by simpa using form 1
  change _ = (n*n) • (F 1 0 + F (-1) 0 - 2 • F 0 0).val
  rw [form, hone]
  simp

end Conrad
