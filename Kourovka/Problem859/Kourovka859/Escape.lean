import Kourovka859.Engel

open Set Topology
open scoped Pointwise commutatorElement
namespace Protasov

variable {G : Type*} [Group G]

private theorem translate_step (x g : G) (i : ℕ) :
    g^i * ⁅x,g⁆ * (g^i)⁻¹ = (g^i * x * (g^i)⁻¹) * (g^(i+1) * x * (g^(i+1))⁻¹)⁻¹ := by
  rw [pow_succ, commutatorElement_def]
  group

/-- Expand the translates before taking membership. The translating element need
not normalize the subgroup. -/
theorem eng_escape (U : Subgroup G) (g k : G) (hk : k ∉ U)
    (s : ℕ) (hs : ∀ i : ℕ, 1 ≤ i → i ≤ s → g^i * k * (g^i)⁻¹ ∈ U) :
    eng s k g ∉ U := by
  have aux (j : ℕ) (hj : j ≤ s) : eng j k g ∉ U ∧
      ∀ i : ℕ, 1 ≤ i → i + j ≤ s → g^i * eng j k g * (g^i)⁻¹ ∈ U := by
    induction j with
    | zero => exact ⟨hk, fun i hi h => hs i hi h⟩
    | succ j ih =>
      obtain ⟨hne,hin⟩ := ih (by omega)
      constructor
      · have h1 := hin 1 le_rfl (by omega)
        rw [eng, ← show (g^0) * ⁅eng j k g, g⁆ * (g^0)⁻¹ = ⁅eng j k g, g⁆ by simp,
          translate_step, U.mul_mem_cancel_right (U.inv_mem h1)]
        simpa using hne
      · intro i hi hij
        rw [eng, translate_step]
        exact U.mul_mem (hin i hi (by omega)) (U.inv_mem (hin (i+1) (by omega) (by omega)))
  exact (aux s le_rfl).1

/-- In the power expansion, the first factor is outside U and the rest are in U. -/
theorem pow_escape (U : Subgroup G) (g k : G) (hk : k ∉ U)
    (s : ℕ) (hs : ∀ i : ℕ, 1 ≤ i → i ≤ s → g^i * k * (g^i)⁻¹ ∈ U) :
    (k*g)^(s+1) * (g^(s+1))⁻¹ ∉ U := by
  induction s with
  | zero => simpa using hk
  | succ s ih =>
    have recstep (j : ℕ) : (k*g)^(j+1) * (g^(j+1))⁻¹ =
        ((k*g)^j * (g^j)⁻¹) * (g^j*k*(g^j)⁻¹) := by
      rw [pow_succ, pow_succ g]
      group
    rw [recstep, U.mul_mem_cancel_right (hs _ (by omega) le_rfl)]
    exact ih fun i hi hj => hs i hi (by omega)

end Protasov
