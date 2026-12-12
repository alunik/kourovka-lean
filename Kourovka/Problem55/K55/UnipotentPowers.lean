import K55.ExampleGamma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

/-! Powers in the Heisenberg group and their conjugates in the cyclic extension. -/

namespace K55

namespace H

lemma pow_coords (h : H) (n : ℕ) : (h^n).x = n * h.x ∧ (h^n).y = n * h.y ∧
    2 * (h^n).z = 2 * n * h.z + n * ((n:ℤ)-1) * h.y * h.x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_x, mul_y, mul_z, ih.1, ih.2.1, Nat.cast_succ]
    refine ⟨by ring, by ring, ?_⟩
    linear_combination ih.2.2

lemma even_power (h : H) (r : ℕ) : h^(2*r) =
    (X^r)^(2*h.x) * (Y^r)^(2*h.y) * (Z^r)^(2*h.z + (2*(r:ℤ)-1)*h.y*h.x) := by
  obtain ⟨hx,hy,hz⟩ := pow_coords h (2*r)
  rw [← zpow_natCast X r, ← zpow_natCast Y r, ← zpow_natCast Z r,
    ← zpow_mul, ← zpow_mul, ← zpow_mul, X_zpow, Y_zpow, Z_zpow]
  apply H.ext
  · simp [hx]; ring
  · simp [hy]; ring
  · simp
    push_cast at hz
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    rw [hz]
    ring

lemma τ_X_pow (r : ℕ) : ∃ c : ℤ, τ (X^r) = (X^r)^2 * Y^r * Z^c := by
  let h := τ (X^r)
  refine ⟨h.z, ?_⟩
  have e : exps h = (2*(r:ℤ), (r:ℤ)) := by
    rw [show h = τ (X^r) by rfl, exps_τ, ← zpow_natCast, exps_zpow]
    simp [D, X]
  have hx : h.x = 2*(r:ℤ) := congrArg Prod.fst e
  have hy : h.y = (r:ℤ) := congrArg Prod.snd e
  have hf := normalForm h
  rw [hx, hy, mul_comm (2:ℤ), zpow_mul, zpow_natCast, zpow_natCast, zpow_ofNat] at hf
  exact hf.symm

lemma τ_Y_pow (r : ℕ) : ∃ c : ℤ, τ (Y^r) = X^r * Y^r * Z^c := by
  let h := τ (Y^r)
  refine ⟨h.z, ?_⟩
  have e : exps h = ((r:ℤ), (r:ℤ)) := by
    rw [show h = τ (Y^r) by rfl, exps_τ, ← zpow_natCast, exps_zpow]
    simp [D, Y]
  have hx : h.x = (r:ℤ) := congrArg Prod.fst e
  have hy : h.y = (r:ℤ) := congrArg Prod.snd e
  have hf := normalForm h
  rw [hx, hy, zpow_natCast, zpow_natCast] at hf
  exact hf.symm

end H

namespace Γ

lemma Z_X : Commute Z X := (H.Z_commute H.X).map ι
lemma Z_Y : Commute Z Y := (H.Z_commute H.Y).map ι

lemma Y_pow_X (r : ℕ) : Y^r * X = Z^r * X * Y^r := by
  have e := H.swap_zpow H.YX (H.Z_commute _) (H.Z_commute _) 1 (r : ℤ)
  simpa [X, Y, Z] using congrArg ι e

lemma iota_T_inv (h : H) : ι h * T⁻¹ = T⁻¹ * ι (H.τ h) := by
  rw [ι_tau, mul_assoc T, inv_mul_cancel_left]

lemma Z_T_inv : Z * T⁻¹ = T⁻¹ * Z := by simpa [Z] using iota_T_inv H.Z

lemma X_pow_T_inv (r : ℕ) : ∃ c : ℤ, X^r * T⁻¹ = T⁻¹ * ((X^r)^2 * Y^r * Z^c) := by
  obtain ⟨c, hc⟩ := H.τ_X_pow r
  refine ⟨c, ?_⟩
  simpa [hc, X, Y, Z] using iota_T_inv (H.X^r)

lemma Y_pow_T_inv (r : ℕ) : ∃ c : ℤ, Y^r * T⁻¹ = T⁻¹ * (X^r * Y^r * Z^c) := by
  obtain ⟨c, hc⟩ := H.τ_Y_pow r
  refine ⟨c, ?_⟩
  simpa [hc, X, Y, Z] using iota_T_inv (H.Y^r)

lemma ι_conjugate (g : Γ) (h : H) : ∃ k : H, ι h * g = g * ι k := by
  have hmem : g⁻¹ * ι h * g ∈ ι.range := by
    rw [ι, SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
    simp
  obtain ⟨k, hk⟩ := hmem
  exact ⟨k, by rw [hk, mul_assoc g⁻¹, mul_inv_cancel_left]⟩

end Γ
end K55
