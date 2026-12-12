import K55.ResidueOp
import K55.Example

/-! Normalize an entire array at once so it has a nonzero reduction. -/

noncomputable section
set_option autoImplicit false
namespace K55.Residue

private lemma period_zpow {G A : Type*} [Group G] {f : G → A} {g : G}
    (h : ∀ x, f (g*x) = f x) (n : ℤ) (x : G) : f (g^n*x) = f x := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, one_mul]
  | succ i ih => rw [add_comm, zpow_add, zpow_one, mul_assoc, h, ih]
  | pred i ih =>
    rw [← h, ← mul_assoc, ← zpow_one_add, show (1 : ℤ) + (-(i:ℤ)-1) = -i by omega]
    exact ih

/-- An invariant real-valued function is determined by a finite rectangle. -/
lemma max_array {m : ℤ} (hm : 0 < m) (f : H → ℝ)
    (hx : ∀ x, f (H.X^m*x) = f x) (hy : ∀ x, f (H.Y^m*x) = f x)
    (hz : ∀ x, f (H.Z*x) = f x) : ∃ x, ∀ y, f y ≤ f x := by
  let I := Finset.Ico (0:ℤ) m
  let r : ℤ × ℤ → H := fun a => ⟨a.1,a.2,0⟩
  have hI : I.Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl,hm⟩⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (I ×ˢ I) (f ∘ r) (hI.product hI)
  refine ⟨r a, fun y => ?_⟩
  let b := (y.x % m, y.y % m)
  have hb : b ∈ I ×ˢ I := Finset.mem_product.mpr
    ⟨Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩,
      Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩⟩
  let z := y.z - m * (y.y/m) * (y.x%m)
  have ey : H.Z ^ z * ((H.X ^ m) ^ (y.x/m) * ((H.Y ^ m) ^ (y.y/m) * r b)) = y := by
    rw [← zpow_mul, ← zpow_mul, H.Z_zpow, H.X_zpow, H.Y_zpow]
    ext <;> simp [r, b, z, Int.mul_ediv_add_emod]
  have ef : f y = f (r b) :=
    (congrArg f ey.symm).trans (by rw [period_zpow hz, period_zpow hx, period_zpow hy])
  exact ef.le.trans (ha b hb)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {D : Step K}

lemma Step.normalize (D : Step K) {a : ℝ} (ha : 0 < a) :
    ∃ j : ℤ, D.v D.t < D.v (D.t ^ (-j)) * a ∧ D.v (D.t ^ (-j)) * a ≤ 1 := by
  obtain ⟨j, hl, hr⟩ := exists_mem_Ico_zpow (inv_pos.mpr ha) ((one_lt_inv₀ D.t_pos).mpr D.t_lt)
  have hj : 0 < (D.v D.t) ^ j := zpow_pos D.t_pos _
  rw [inv_zpow, inv_le_inv₀ hj ha] at hl
  rw [inv_zpow, inv_lt_inv₀ ha (zpow_pos D.t_pos _), zpow_add_one₀ D.t_pos.ne'] at hr
  refine ⟨j, ?_⟩
  rw [map_zpow₀, zpow_neg, lt_inv_mul_iff₀ hj, inv_mul_le_iff₀ hj, mul_one]
  exact ⟨hr, hl⟩

lemma scale_array (D : Step K) (p : Gauge D.v V) (w : H → V) {m : ℕ} (hm : 0 < m)
    (hn : ∃ h, w h ≠ 0)
    (hx : ∀ h, p (w (H.X^m*h)) = p (w h)) (hy : ∀ h, p (w (H.Y^m*h)) = p (w h))
    (hz : ∀ h, p (w (H.Z*h)) = p (w h)) :
    ∃ j : ℤ, (∀ h, p (D.t ^ (-j) • w h) ≤ 1) ∧ ∃ h, D.v D.t < p (D.t ^ (-j) • w h) := by
  obtain ⟨x,hx'⟩ := max_array (Int.natCast_pos.mpr hm) (fun y => p (w y))
    (by simpa using hx) (by simpa using hy) hz
  obtain ⟨a,ha⟩ := hn
  have hpos := ((p.nonneg _).lt_of_ne (Ne.symm ((p.zero_iff _).not.mpr ha))).trans_le (hx' a)
  obtain ⟨j, hl, hr⟩ := D.normalize hpos
  refine ⟨j, fun h => ?_, x, ?_⟩
  · rw [p.smul]
    exact (mul_le_mul_of_nonneg_left (hx' h) (D.v.nonneg _)).trans hr
  · rwa [p.smul]

end K55.Residue
