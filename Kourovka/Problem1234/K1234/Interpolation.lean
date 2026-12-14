import K1234.Statement

namespace Kazarin

/-- The nodes are indexed by positive degrees up to the quotient order.
Solving the Vandermonde system over the rationals also works for the empty system. -/
theorem interpolate (q : ℕ) : ∃ p : Fin q → ℚ, Fits q p := by
  let d : Fin q → ℚ := fun i => ↑(i.val + 1 : ℕ)
  let v : Fin q → ℚ := fun i => ((d i)^2)⁻¹
  have hd (i : Fin q) : 0 ≤ d i := by unfold d; positivity
  have hv : Function.Injective v := by
    intro i j hij
    simp only [v, inv_inj, sq_eq_sq₀ (hd i) (hd j)] at hij
    unfold d at hij
    have h : i.val + 1 = j.val + 1 := by exact_mod_cast hij
    exact Fin.ext (Nat.add_right_cancel h)
  have hs : Function.Surjective (Matrix.vandermonde v).mulVec := by
    rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    exact hv
  obtain ⟨p, hp⟩ := hs d
  refine ⟨p, ?_⟩
  intro n hn hnq
  let i : Fin q := ⟨n - 1, by omega⟩
  have hi : d i = n := by
    change ((n - 1 + 1 : ℕ) : ℚ) = ↑n
    rw [Nat.sub_add_cancel hn]
  have hq : ∑ g : Fin q, p g * (((n : ℚ)^2)⁻¹)^g.val = (n : ℚ) := by
    have he : ∑ g : Fin q, (v i)^g.val * p g = d i := congrFun hp i
    simpa only [v, hi, mul_comm (p _)] using he
  have hr := congrArg (fun x : ℚ => (x : ℝ)) hq
  simpa using hr

end Kazarin
