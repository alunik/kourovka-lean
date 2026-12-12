import Poizat.Uniform
import Poizat.Tests

open Set Filter
open scoped Classical

namespace Poizat
variable {G : Type*} [Group G]

/-- A bounded block of letters from A generating g together with F. Inserting
one extra letter keeps the block nonempty even when the word only uses F. -/
private theorem letters {F : Set G} {m : ℕ} {A : Set G}
    (hw : ball m (F ∪ A) = Set.univ) (hA : A.Nonempty) (g : G) :
    ∃ s : Finset G, (↑s : Set G) ⊆ A ∧ s.Nonempty ∧ s.card ≤ m + 1 ∧
      g ∈ Subgroup.closure (F ∪ (↑s : Set G)) := by
  have hg : g ∈ ball m (F ∪ A) := hw.symm ▸ Set.mem_univ g
  obtain ⟨t, ht, htS, hgt⟩ := support hg
  obtain ⟨x, hx⟩ := hA
  let u := t.filter fun y => y ∈ A
  have hu : u.card ≤ m := (Finset.card_filter_le _ _).trans ht
  refine ⟨insert x u, ?_, ⟨x, Finset.mem_insert_self _ _⟩,
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hu), ?_⟩
  · rw [Finset.coe_insert]
    exact Set.insert_subset hx (fun _ hy => (Finset.mem_filter.mp hy).2)
  · have hsub : (↑t : Set G) ⊆ F ∪ (↑(insert x u) : Set G) := by
      intro y hy
      rcases htS hy with hf | ha
      · exact Or.inl hf
      · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy, ha⟩))
    exact Subgroup.closure_mono hsub (ball_subset_closure m _ hgt)

/-- Extend the requirements on the labels to an ultrafilter. The support
bound applies to the whole block, without assuming independent coordinates. -/
theorem labels {F : Set G} {m : ℕ} {p : Ultrafilter G}
    (hw : ∀ A ∈ p, ball m (F ∪ A) = Set.univ) (g : G) :
    ∃ R : Blocks G, (∀ A ∈ p, ∀ᶠ (s : Finset G) in (R : Filter (Finset G)), (↑s : Set G) ⊆ A) ∧
      ∀ᶠ (s : Finset G) in (R : Filter (Finset G)),
        s.Nonempty ∧ s.card ≤ m + 1 ∧ g ∈ Subgroup.closure (F ∪ (↑s : Set G)) := by
  let base (A : Set G) : Set (Finset G) :=
    {s | (↑s : Set G) ⊆ A ∧ s.Nonempty ∧ s.card ≤ m + 1 ∧
      g ∈ Subgroup.closure (F ∪ (↑s : Set G))}
  have hbase : Monotone base := fun _ _ h _ hs => ⟨hs.1.trans h, hs.2⟩
  have huniv : Set.univ ∈ p := Filter.univ_mem (f := p.toFilter)
  let L : Filter (Finset G) := {
    sets := {E | ∃ A ∈ p, base A ⊆ E}
    univ_sets := ⟨Set.univ, huniv, Set.subset_univ _⟩
    sets_of_superset := by
      rintro E E' ⟨A, hA, hE⟩ h
      exact ⟨A, hA, hE.trans h⟩
    inter_sets := by
      rintro E E' ⟨A, hA, hE⟩ ⟨B, hB, hE'⟩
      exact ⟨A ∩ B, Filter.inter_mem (f := p.toFilter) hA hB,
        Set.subset_inter ((hbase Set.inter_subset_left).trans hE)
          ((hbase Set.inter_subset_right).trans hE')⟩ }
  have : L.NeBot := by
    refine ⟨fun heq => ?_⟩
    have hn : (∅ : Set (Finset G)) ∈ L := by
      rw [heq]
      simp
    obtain ⟨A, hA, hE⟩ := hn
    obtain ⟨s, hs⟩ := letters (hw A hA) (Ultrafilter.nonempty_of_mem hA) g
    exact hE hs
  refine ⟨Ultrafilter.of L, ?_, ?_⟩
  · intro A hA
    apply Filter.Eventually.filter_mono (Ultrafilter.of_le L)
    exact ⟨A, hA, fun _ h => h.1⟩
  · apply Filter.Eventually.filter_mono (Ultrafilter.of_le L)
    exact ⟨Set.univ, huniv, fun _ h => h.2⟩

end Poizat
