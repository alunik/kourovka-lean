import Kourovka859.Common
import Kourovka859.Local
import Kourovka859.Mono

open Set Topology
open scoped Pointwise
namespace Protasov

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem local_image {Q : Type*} [Group Q] (ln : LocalNil G)
    (q : G →* Q) (hq : Function.Surjective q) : LocalNil Q := by
  intro H hh
  obtain ⟨S,rfl,hs⟩ := H.fg_iff.mp hh
  choose t ht using hq
  let K := Subgroup.closure (t '' S)
  have hK : K.FG := K.fg_iff.mpr ⟨_,rfl,hs.image t⟩
  have h : K.map q = Subgroup.closure S := by
    unfold K
    rw [MonoidHom.map_closure, image_image]
    simp only [ht, Set.image_id']
  rw [← h]
  have := ln K hK
  exact Group.nilpotent_of_surjective _ (q.subgroupMap_surjective K)

private def radSub (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Subgroup G where
  carrier := Rad G
  one_mem' := ⟨⊥,inferInstance,by rw [Subgroup.coe_bot]; exact isCompact_singleton,
    Subgroup.one_mem _⟩
  inv_mem' := by
    rintro a ⟨K,hn,hc,ha⟩
    exact ⟨K,hn,hc,K.inv_mem ha⟩
  mul_mem' := by
    rintro a b ⟨K,hn,hc,ha⟩ ⟨L,hm,hd,hb⟩
    have h := Good.sup (K := K) (L := L) ⟨hn,hc⟩ ⟨hm,hd⟩
    exact ⟨_,h.1,h.2,Subgroup.mem_sup_of_normal_left.mpr ⟨a,ha,b,hb,rfl⟩⟩

private theorem compact_of_compact_quotient (J : Subgroup G) [J.Normal]
    (hc : IsCompact (J : Set G)) (hq : IsCompact (Set.univ : Set (G ⧸ J))) :
    IsCompact (Set.univ : Set G) := by
  have hp : IsProperMap (QuotientGroup.mk : G → G ⧸ J) := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
      ⟨QuotientGroup.continuous_mk,QuotientGroup.isClosedMap_coe hc,?_⟩
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    have e : (QuotientGroup.mk : G → G ⧸ J) ⁻¹' {(x : G ⧸ J)} =
        (fun t => x * t) '' (J : Set G) := by
      ext g
      rw [mem_preimage, mem_singleton_iff, eq_comm, QuotientGroup.eq]
      constructor
      · exact fun h => ⟨_,h,mul_inv_cancel_left _ _⟩
      · rintro ⟨t,ht,rfl⟩
        simpa using ht
    rw [e]
    exact hc.image (continuous_const.mul continuous_id)
  simpa using hp.isCompact_preimage hq

variable [LocallyCompactSpace G]

theorem rad_dense (ln : LocalNil G) (sm : Small G) (no : NoOpen G) :
    Dense (Rad G) := by
  have hnorm : (radSub G).Normal := by
    constructor
    rintro x ⟨K,hn,hc,hx⟩ g
    exact ⟨K,hn,hc,hn.conj_mem x hx g⟩
  let J := (radSub G).topologicalClosure
  have hj : J.Normal := Subgroup.is_normal_topologicalClosure _
  have hjc : IsClosed (J : Set G) := (radSub G).isClosed_topologicalClosure
  have ht : J = ⊤ := by
    by_contra hp
    have hc := sm J hj hjc hp
    let _ : IsClosed (J : Set G) := hjc
    let q := QuotientGroup.mk' J
    have hq := QuotientGroup.mk'_surjective J
    have sim : ∀ H : Subgroup (G ⧸ J), H.Normal → IsClosed (H : Set (G ⧸ J)) →
        H ≠ ⊤ → H = ⊥ := by
      intro H hn hcl hpr
      have hnp : H.comap q ≠ ⊤ := fun h => hpr (Subgroup.comap_injective hq
        (h.trans (Subgroup.comap_top q).symm))
      have hn' := hn.comap q
      have hc' := sm (H.comap q) hn' (hcl.preimage QuotientGroup.continuous_mk) hnp
      apply bot_unique
      intro y hy
      obtain ⟨x,rfl⟩ := hq y
      exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr
        ((radSub G).le_topologicalClosure ⟨H.comap q,hn',hc',hy⟩))
    have comm := simple_comm (local_image ln q hq) sim
    have compact := compact_of_compact_quotient J hc (abelian_compact comm sim)
    exact no ⟨⊤,inferInstance,isOpen_univ,compact⟩
  exact J.eq_top_iff'.mp ht

end Protasov
