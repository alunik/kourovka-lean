import Arnautov.Basic
import Mathlib.Tactic.NormNum

/-! The strictly decreasing sequence of additive subgroups of the rational line. -/
namespace Arnautov

def D (k : ℕ) : AddSubgroup ℚ := AddSubgroup.zmultiples (2 ^ k : ℚ)

theorem generator_mem (k : ℕ) : (2 ^ k : ℚ) ∈ D k := by
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul _⟩

theorem D_step (k : ℕ) : D (k + 1) ≤ D k := by
  intro q h
  obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  apply (D k).zsmul_mem
  rw [pow_succ, mul_two]
  exact (D k).add_mem (generator_mem k) (generator_mem k)

theorem generator_out (k : ℕ) : (2 ^ k : ℚ) ∉ D (k + 1) := by
  intro h
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  rw [zsmul_eq_mul, pow_succ, mul_comm (2 ^ k : ℚ), ← mul_assoc] at hz
  have hq : (z : ℚ) * 2 = 1 := by
    apply mul_right_cancel₀ (show (2 : ℚ) ^ k ≠ 0 from pow_ne_zero k (by norm_num))
    rw [one_mul, hz]
  have hi : z * 2 = 1 := by exact_mod_cast hq
  omega

end Arnautov
