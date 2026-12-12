import K1537.Base
import Mathlib.GroupTheory.Subgroup.Centralizer

open Subgroup
namespace K1537
variable {G : Type*} [Group G]

abbrev cent (A : Subgroup G) : Subgroup G := centralizer (A : Set G)

lemma cent_rev {A B : Subgroup G} (h : A ≤ B) : cent B ≤ cent A :=
  centralizer_le h

lemma le_double (A : Subgroup G) : A ≤ cent (cent A) :=
  le_centralizer_iff.mpr le_rfl

lemma cent_closed (A : Subgroup G) (h : ∃ s : Set G, A = centralizer s) :
    cent (cent A) = A := by
  obtain ⟨s, rfl⟩ := h
  exact le_antisymm (centralizer_le (show s ⊆ cent (centralizer s) from
    fun x hx => mem_centralizer_iff.mpr fun y hy => (mem_centralizer_iff.mp hy x hx).symm))
    (le_double _)

theorem maxCent (mc : MC G) (F : Set (Subgroup G)) (hne : F.Nonempty)
    (hc : ∀ K ∈ F, ∃ s : Set G, K = centralizer s) :
    ∃ K ∈ F, ∀ J ∈ F, K ≤ J → J ≤ K := by
  obtain ⟨_, ⟨K,hK,rfl⟩,hmin⟩ := mc (cent '' F) (hne.image cent)
    (by rintro _ ⟨K,_,rfl⟩; exact ⟨K,rfl⟩)
  refine ⟨K,hK,fun J hJ hk => ?_⟩
  have h := cent_rev (hmin (cent J) ⟨J,hJ,rfl⟩ (cent_rev hk))
  rwa [cent_closed _ (hc K hK), cent_closed _ (hc J hJ)] at h

end K1537
