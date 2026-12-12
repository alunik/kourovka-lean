import Kourovka859.Basic

open Set Topology
open scoped Pointwise
namespace Protasov
variable {G : Type*} [Group G]

/-- Intersection of the conjugates of U by elements of K. -/
def shield (K U : Subgroup G) : Subgroup G where
  carrier := {x | ∀ a ∈ K, a * x * a⁻¹ ∈ U}
  one_mem' a _ := by simp
  inv_mem' {_} h a ha := by rw [← conj_inv]; exact U.inv_mem (h a ha)
  mul_mem' {_ _} h h' a ha := by rw [← conj_mul]; exact U.mul_mem (h a ha) (h' a ha)

theorem mem_shield {x : G} {K U : Subgroup G} :
    x ∈ shield K U ↔ ∀ a ∈ K, a * x * a⁻¹ ∈ U := Iff.rfl

theorem shield_le (K U : Subgroup G) : shield K U ≤ U := by
  intro x hx
  simpa using (mem_shield.mp hx) 1 K.one_mem

theorem shield_conj {K U : Subgroup G} {a x : G} (ha : a ∈ K)
    (hx : x ∈ shield K U) : a * x * a⁻¹ ∈ shield K U := by
  refine mem_shield.mpr fun b hb => ?_
  rw [mul_assoc, mul_assoc, ← mul_inv_rev, ← mul_assoc, ← mul_assoc]
  exact (mem_shield.mp hx) (b*a) (K.mul_mem hb ha)

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem shield_open {K U : Subgroup G} (hk : IsCompact (K : Set G))
    (hu : IsOpen (U : Set G)) : IsOpen (shield K U : Set G) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have ho : IsOpen ((fun p : G × G => p.1 * p.2 * p.1⁻¹) ⁻¹' (U : Set G)) :=
    hu.preimage (by fun_prop)
  obtain ⟨s,t,_,ht,hks,hxt,hsub⟩ := generalized_tube_lemma hk
    (isCompact_singleton (x := x)) ho (by
      rintro ⟨a,b⟩ ⟨ha,hb⟩
      change b = x at hb
      subst b
      exact mem_shield.mp hx a ha)
  exact ⟨t, fun y hy => mem_shield.mpr (fun a ha => hsub (a := (a,y)) ⟨hks ha,hy⟩),
    ht,hxt (mem_singleton _)⟩

theorem Good.sup {K L : Subgroup G} (hK : Good K) (hL : Good L) : Good (K ⊔ L) := by
  let _ := hK.1
  let _ := hL.1
  refine ⟨inferInstance, ?_⟩
  have h : ((K ⊔ L : Subgroup G) : Set G) = (K : Set G) * (L : Set G) := by
    ext x
    exact Subgroup.mem_sup_of_normal_right
  rw [h]
  exact hK.2.mul hL.2

end Protasov
