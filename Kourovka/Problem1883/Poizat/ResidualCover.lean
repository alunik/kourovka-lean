import Poizat.Basic
import Mathlib.GroupTheory.CosetCover

open Set Filter
open scoped Pointwise

namespace Poizat.Residual
variable {G : Type*} [Group G]

/-- Neumann's lemma supplies the finite intersection property for the
complements of all cosets of subgroups of infinite index. -/
theorem coset_ultrafilter (G : Type*) [Group G] :
    ∃ p : Ultrafilter G, ∀ H : Subgroup G, ¬ H.FiniteIndex →
      ∀ g : G, (g • (H : Set G))ᶜ ∈ p := by
  classical
  let C : Set (Set G) := {A | ∃ (H : Subgroup G) (g : G),
    ¬ H.FiniteIndex ∧ A = (g • (H : Set G))ᶜ}
  have hip (T : Finset (Set G)) (hT : (T : Set (Set G)) ⊆ C) :
      (⋂₀ (T : Set (Set G))).Nonempty := by
    have hh (i : T) : ∃ (H : Subgroup G) (g : G),
        ¬ H.FiniteIndex ∧ i.val = (g • (H : Set G))ᶜ := hT i.property
    choose H g hfi heq using hh
    by_contra hno
    have hcov : ⋃ i ∈ (Finset.univ : Finset T), g i • (H i : Set G) = Set.univ := by
      apply Set.iUnion₂_eq_univ_iff.mpr
      intro x
      by_contra hx
      refine hno ⟨x, Set.mem_sInter.mpr fun A hA => ?_⟩
      let i : T := ⟨A, hA⟩
      change x ∈ i.val
      rw [heq]
      exact fun hm => hx ⟨i, Finset.mem_univ i, hm⟩
    obtain ⟨i, _, hi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hcov
    exact hfi i hi
  obtain ⟨p, hp⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty C hip
  exact ⟨p, fun H hH g => hp ⟨H, g, hH, rfl⟩⟩

theorem good_of_test_set [Infinite G] {F : Set G} (hf : F.Finite)
    (ht : ∀ H : Subgroup G, F ⊆ H → H.FiniteIndex → H = ⊤) :
    ∃ p : Ultrafilter G, Good F p := by
  obtain ⟨p, hp⟩ := coset_ultrafilter G
  refine ⟨p, hf, ?_, ?_⟩
  · intro s hs
    apply Ultrafilter.compl_mem_iff_notMem.mpr
    intro hm
    obtain ⟨x, _, he⟩ := Ultrafilter.eq_pure_of_finite_mem hs hm
    have hb : ¬ (⊥ : Subgroup G).FiniteIndex :=
      Subgroup.not_finiteIndex_iff.mpr (Subgroup.index_bot.trans Nat.card_eq_zero_of_infinite)
    have hn := hp ⊥ hb x
    rw [he, Ultrafilter.mem_pure] at hn
    apply hn
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, inv_mul_cancel]
    exact Subgroup.one_mem _
  · intro A hA
    let H := Subgroup.closure (F ∪ A)
    by_cases hi : H.FiniteIndex
    · exact ht H (fun _ hx => Subgroup.subset_closure (Or.inl hx)) hi
    have hcomp := hp H hi 1
    rw [one_smul] at hcomp
    exact (Ultrafilter.compl_mem_iff_notMem.mp hcomp
      (Filter.mem_of_superset hA (fun _ hx => Subgroup.subset_closure (Or.inr hx)))).elim

end Poizat.Residual
