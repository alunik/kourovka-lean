import K1537.Layers
import Mathlib.Algebra.Group.Subgroup.Pointwise

namespace K1537
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G]

/-- Projection properties needed from the soluble quotient. -/
def BoundedImages (H C : Subgroup G) : Prop :=
  ∀ F : Set (Subgroup G), F.Nonempty → (∀ A ∈ F, A ≤ H) →
    ∃ I ∈ F, ∀ J ∈ F, I ≤ J → ∀ x ∈ J, ∃ i ∈ I, i⁻¹ * x ∈ C

theorem minOn (mc : MC G) (F : Set (Subgroup G)) (hn : F.Nonempty)
    (f : Subgroup G → Subgroup G) (hf : Monotone f) :
    ∃ I ∈ F, ∀ J ∈ F, I ≤ J → cent (f J) = cent (f I) := by
  obtain ⟨_,⟨I,hi,rfl⟩,h⟩ :=
    mc ((fun A => cent (f A)) '' F) (hn.image _)
      (by rintro _ ⟨J,_,rfl⟩; exact ⟨f J,rfl⟩)
  refine ⟨I,hi,fun J hj he => ?_⟩
  have hle := cent_rev (hf he)
  exact le_antisymm hle (h _ ⟨J,hj,rfl⟩ hle)

lemma simultaneous (mc : MC G) {F : Set (Subgroup G)} (hne : F.Nonempty)
    {H C : Subgroup G} (hf : ∀ A ∈ F, A ≤ H) (hq : BoundedImages H C) :
    ∃ I ∈ F, ∀ J ∈ F, I ≤ J →
      (∀ x ∈ J, ∃ i ∈ I, i⁻¹ * x ∈ C) ∧
      cent (J ⊓ C) = cent (I ⊓ C) ∧
      cent ⁅J ⊓ C,J ⊓ C⁆ = cent ⁅I ⊓ C,I ⊓ C⁆ := by
  obtain ⟨A,hA,ha⟩ := hq F hne hf
  obtain ⟨B,⟨hB,hab⟩,hb⟩ := minOn mc {J ∈ F | A ≤ J} ⟨A,hA,le_rfl⟩
    (fun J => J ⊓ C) (fun _ _ h => inf_le_inf_right _ h)
  obtain ⟨I,⟨hi,hbi⟩,h⟩ := minOn mc {J ∈ F | B ≤ J} ⟨B,hB,le_rfl⟩
    (fun J => ⁅J ⊓ C,J ⊓ C⁆)
    (fun _ _ e => commutator_mono (inf_le_inf_right _ e) (inf_le_inf_right _ e))
  refine ⟨I,hi,fun J hj hij => ⟨?_,?_,h J ⟨hj,hbi.trans hij⟩ hij⟩⟩
  · intro x hx
    obtain ⟨i,hiA,he⟩ := ha J hj (hab.trans (hbi.trans hij)) x hx
    exact ⟨i,hbi (hab hiA), he⟩
  · exact (hb J ⟨hj,hab.trans (hbi.trans hij)⟩ (hbi.trans hij)).trans
      (hb I ⟨hi,hab.trans hbi⟩ hbi).symm

lemma collect {I C H : Subgroup G} {T : Set (Subgroup G)}
    (hi : I ∈ T) (ht : ∀ J ∈ T, I ≤ J) (hh : I ≤ H)
    (hc : H ≤ normalizer (C : Set G))
    (he : ∀ J ∈ T, ∀ x ∈ J, ∃ i ∈ I, i⁻¹ * x ∈ C) :
    sSup T ⊓ C ≤ ⨆ J : T, J.val ⊓ C := by
  let U := ⨆ J : T, J.val ⊓ C
  have hun : I ≤ normalizer (U : Set G) := by
    refine le_trans (le_iInf ?_) (iInf_normalizer_le_normalizer_iSup
      (fun J : T => J.val ⊓ C))
    intro J
    exact le_trans (le_inf ((ht J.val J.property).trans J.val.le_normalizer)
      (hh.trans hc)) inf_normalizer_le_normalizer_inf
  have hus : U ≤ C := iSup_le fun _ => inf_le_right
  have hsup : sSup T ≤ I ⊔ U := by
    refine sSup_le fun J hj x hx => ?_
    obtain ⟨i,hii,hiC⟩ := he J hj x hx
    have hm : i⁻¹ * x ∈ J ⊓ C := ⟨J.mul_mem (J.inv_mem (ht J hj hii)) hx, hiC⟩
    have hju : J ⊓ C ≤ U := le_iSup (fun A : T => A.val ⊓ C) ⟨J,hj⟩
    simpa only [mul_inv_cancel_left] using mul_mem_sup hii (hju hm)
  intro x hx
  have hm : x ∈ ((I ⊔ U : Subgroup G) : Set G) := hsup hx.1
  rw [coe_mul_of_left_le_normalizer_right _ _ hun] at hm
  obtain ⟨i,hii,u,hu,rfl⟩ := hm
  have hiC : i ∈ C := by
    simpa only [mul_inv_cancel_right] using C.mul_mem hx.2 (C.inv_mem (hus hu))
  have hiu : I ⊓ C ≤ U := le_iSup (fun A : T => A.val ⊓ C) ⟨I,hi⟩
  exact U.mul_mem (hiu ⟨hii,hiC⟩) hu

end K1537
