import Kourovka859.Common

open Set Topology
open scoped Pointwise
namespace Protasov

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem no_finite (sm : Small G) (no : NoOpen G) : NoFinite G := by
  intro H ho hf
  by_contra hp
  have hc := H.normalCore_isClosed (H.isClosed_of_isOpen ho)
  exact no ⟨H.normalCore, inferInstance, H.normalCore.isOpen_of_isClosed_of_finiteIndex hc,
    sm _ inferInstance hc (fun e => hp (top_unique (e ▸ H.normalCore_le)))⟩

theorem sup_ne (nf : NoFinite G) {K H : Subgroup G} (hk : Good K)
    (ho : IsOpen (H : Set G)) (hp : H ≠ ⊤) : K ⊔ H ≠ ⊤ := by
  let := hk.1
  let : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology ho
  intro eq
  have sur : (QuotientGroup.mk : G → G ⧸ H) '' (K : Set G) = Set.univ := by
    apply eq_univ_of_forall
    intro q
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨a,ha,b,hb,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp
      ((K ⊔ H).eq_top_iff'.mp eq x)
    exact ⟨a,ha,QuotientGroup.eq.mpr (by simpa using hb)⟩
  have hf : Finite (G ⧸ H) := by
    rw [← finite_univ_iff, ← sur]
    exact (hk.2.image QuotientGroup.continuous_mk).finite_of_discrete
  exact hp (nf H ho H.finiteIndex_of_finite_quotient)

theorem thin_mul (nf : NoFinite G) {K : Subgroup G} (hk : Good K) {B : Set G}
    (hb : Thin B) : Thin ((K : Set G) * B) := by
  let := hk.1
  induction hb with
  | empty => rw [Set.mul_empty]; exact .empty
  | union _ _ ha hb => rw [Set.mul_union]; exact .union ha hb
  | coset H a ho hp =>
    have eq : (K : Set G) * {g : G | g * a⁻¹ ∈ H} = {g : G | g * a⁻¹ ∈ K ⊔ H} := by
      ext g
      rw [mem_mul, mem_ofPred_eq, Subgroup.mem_sup_of_normal_left]
      constructor
      · rintro ⟨x,hx,y,hy,rfl⟩
        exact ⟨x,hx,y * a⁻¹,hy,(mul_assoc _ _ _).symm⟩
      · rintro ⟨x,hx,y,hy,eq⟩
        refine ⟨x,hx,y*a,by simpa using hy,?_⟩
        rw [← mul_assoc, eq, inv_mul_cancel_right]
    rw [eq]
    exact .coset _ _ (Subgroup.isOpen_mono le_sup_right ho) (sup_ne nf hk ho hp)

end Protasov
