import Kourovka1490.Choose
namespace Kourovka1490.Gap
open Kourovka1489
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] {v x z : G} {i j k m b p : ℕ}

private theorem commute_calculation (h : z*x=x*z)
    (ha : Commute ⁅v,z⁆ ⁅v,x⁆) (hc : ⁅⁅v,z⁆,x⁆ ∈ Subgroup.center G) :
    ⁅⁅v,x⁆,z⁆ = ⁅⁅v,z⁆,x⁆ := by
  have swap : ⁅v,z⁆⁻¹ * ⁅⁅v,z⁆,x⁆ * ⁅v,x⁆⁻¹ = ⁅v,x⁆⁻¹ * ⁅⁅v,x⁆,z⁆ * ⁅v,z⁆⁻¹ := by
    calc
      _ = (x*z)*v*(x*z)⁻¹*v⁻¹ := by simp only [commutatorElement_def]; group
      _ = (z*x)*v*(z*x)⁻¹*v⁻¹ := by rw [h]
      _ = _ := by simp only [commutatorElement_def]; group
  have hB := Subgroup.mem_center_iff.mp hc ⁅v,x⁆⁻¹
  have hA := Subgroup.mem_center_iff.mp hc ⁅v,z⁆⁻¹
  have hh : ⁅v,z⁆⁻¹ * ⁅⁅v,z⁆,x⁆ * ⁅v,x⁆⁻¹ =
      ⁅v,x⁆⁻¹ * ⁅⁅v,z⁆,x⁆ * ⁅v,z⁆⁻¹ := by
    rw [hA,hB,mul_assoc,mul_assoc,ha.inv_left.inv_right.eq]
  exact mul_left_cancel (mul_right_cancel (swap.symm.trans hh))

theorem commutation (hv : v ∈ gamma G i) (hz : ⁅v,z⁆ ∈ gamma G (i+k))
    (h : ⁅z,x⁆ ∈ gamma G (i+k+2)) :
    QuotientGroup.mk' (gamma G (i+k+2)) ⁅⁅v,x⁆,z⁆ =
      QuotientGroup.mk' (gamma G (i+k+2)) ⁅⁅v,z⁆,x⁆ := by
  let f := QuotientGroup.mk' (gamma G (i+k+2))
  have hx : ⁅v,x⁆ ∈ gamma G (i+1) :=
    Subgroup.commutator_mem_commutator hv (Subgroup.mem_top x)
  have hh : ⁅⁅v,z⁆,⁅v,x⁆⁆ ∈ gamma G (i+k+2) :=
    LongPower.gamma_anti G (show i+k+2 ≤ i+k+(i+1)+1 by omega)
      (Power.gamma_comm G _ _ (Subgroup.commutator_mem_commutator hz hx))
  simp only [map_commutatorElement]
  apply commute_calculation
  · rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr h
  · change ⁅f v,f z⁆ * ⁅f v,f x⁆ = ⁅f v,f x⁆ * ⁅f v,f z⁆
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement,
      ← map_commutatorElement, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr hh
  · rw [← map_commutatorElement, ← map_commutatorElement]
    exact layer_central G (i+k+1)
      ⟨_,Subgroup.commutator_mem_commutator hz (Subgroup.mem_top x),rfl⟩

end Kourovka1490.Gap
