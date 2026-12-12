import Obstruction.Base

noncomputable section
namespace K108

open Filter Topology

private def phase (k : ℕ) (z : ℂ) (v : V) : V :=
  v + (z - 1) • axis k (v k)

private theorem phase_apply (k : ℕ) (z : ℂ) (v : V) (j : ℕ) :
    phase k z v j = if j = k then z * v j else v j := by
  change v j + (z - 1) * axis k (v k) j = _
  by_cases h : j = k
  · subst j
    rw [axis, lp.single_apply_self, ite_eq_left rfl, sub_mul, one_mul, add_comm, sub_add_cancel]
  · rw [axis, lp.single_apply_ne _ _ _ h, mul_zero, add_zero, ite_eq_right h]

/-- Multiply only coordinate `k` by the imaginary unit. -/
def turn (k : ℕ) : K where
  toFun := phase k Complex.I
  invFun := phase k (-Complex.I)
  left_inv v := by
    apply lp.ext
    funext j
    by_cases h : j = k <;> simp [phase_apply, h, ← mul_assoc]
  right_inv v := by
    apply lp.ext
    funext j
    by_cases h : j = k <;> simp [phase_apply, h, ← mul_assoc]
  map_add' v w := by
    apply lp.ext
    funext j
    by_cases h : j = k <;> simp [phase_apply, h, mul_add]
  map_smul' c v := by
    apply lp.ext
    funext j
    by_cases h : j = k <;> simp [phase_apply, h, smul_eq_mul, mul_left_comm]
  norm_map' v := by
    change ‖phase k Complex.I v‖ = ‖v‖
    have hn (j : ℕ) : ‖phase k Complex.I v j‖ = ‖v j‖ := by
      by_cases h : j = k <;> simp [phase_apply, h]
    exact le_antisymm (lp.norm_mono (by simp) fun j => (hn j).le)
      (lp.norm_mono (by simp) fun j => (hn j).ge)

theorem turn_axis (k : ℕ) (t : ℂ) :
    turn k (axis k t) = axis k (Complex.I * t) := by
  change phase k Complex.I (axis k t) = _
  apply lp.ext
  funext j
  by_cases h : j = k <;> simp [phase_apply, h, axis]

/-- The rotations converge strongly since the coordinate summands tend to zero. -/
theorem turn_tendsto : Tendsto turn atTop (𝓝 (1 : K)) := by
  have hi : IsInducing (fun u : K => (u : V → V)) := ⟨rfl⟩
  apply hi.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro v
  have h : Tendsto (fun k => axis k (v k)) atTop (𝓝 (0 : V)) :=
    (lp.hasSum_single (by simp) v).summable.tendsto_atTop_zero
  change Tendsto (fun k => v + (Complex.I - 1) • axis k (v k)) atTop (𝓝 v)
  simpa only [smul_zero, add_zero] using
    (tendsto_const_nhds (x := v)).add (h.const_smul (Complex.I - 1))

end K108
