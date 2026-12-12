import K2148.Metric
import Mathlib.Algebra.Group.Conj

/-! The subgroup preserving the commensurability class of an infinite cyclic group. -/
namespace K2148

variable {G : Type} [Group G]

def CommAxis (a : G) : Subgroup G where
  carrier := {g | ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ g * a ^ i * g⁻¹ = a ^ j}
  one_mem' := ⟨1, 1, by decide, by decide, by simp⟩
  mul_mem' := by
    rintro g h ⟨i,j,hi,hj,hg⟩ ⟨k,l,hk,hl,hh⟩
    refine ⟨k*i, j*l, mul_ne_zero hk hi, mul_ne_zero hj hl, ?_⟩
    calc
      g*h * a^(k*i) * (g*h)⁻¹ = g * (h * a^(k*i) * h⁻¹) * g⁻¹ := by group
      _ = a^(j*l) := by
        rw [zpow_mul, ← conj_zpow, hh, ← zpow_mul, mul_comm l i, zpow_mul,
          ← conj_zpow, hg, zpow_mul]
  inv_mem' := by
    rintro g ⟨i,j,hi,hj,hg⟩
    refine ⟨j,i,hj,hi,?_⟩
    rw [← hg]
    group

theorem mem_CommAxis {a g : G} : g ∈ CommAxis a ↔
    ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ g * a^i * g⁻¹ = a^j := Iff.rfl

theorem mem_CommAxis_of_commute {a g : G} (h : Commute g a) : g ∈ CommAxis a :=
  (mem_CommAxis).mpr ⟨1,1,by decide,by decide,by rw [zpow_one, h.eq, mul_inv_cancel_right]⟩

theorem CommAxis_zpow (a : G) {i : ℤ} (hi : i ≠ 0) : CommAxis (a ^ i) = CommAxis a := by
  ext g
  rw [mem_CommAxis, mem_CommAxis]
  constructor
  · rintro ⟨j,k,hj,hk,h⟩
    exact ⟨i*j,i*k,mul_ne_zero hi hj,mul_ne_zero hi hk,by rwa [zpow_mul,zpow_mul]⟩
  · rintro ⟨j,k,hj,hk,h⟩
    refine ⟨j,k,hj,hk,?_⟩
    rw [← zpow_mul, mul_comm i, zpow_mul, ← conj_zpow, h, ← zpow_mul, mul_comm k, zpow_mul]

end K2148
