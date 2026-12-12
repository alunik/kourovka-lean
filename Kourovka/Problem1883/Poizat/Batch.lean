import Poizat.Extend

namespace Poizat
open Filter Set
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] {F : Set G} {T : Tests G} {k N : ℕ}

def Ready (F : Set G) (N : ℕ) (g : G) (Q : Blocks G) : Prop :=
  ∀ D : Finset G, ∀ᶠ (s : Finset G) in (Q : Filter (Finset G)),
    s.card ≤ N ∧ g ∈ Subgroup.closure (F ∪ (↑s : Set G)) ∧ ¬s ⊆ D

/-- Take a finite ordered union of independent blocks, one for each label.
Any single test at the next order transfers as soon as it holds in each block. -/
theorem batch (c : Closed T (k+1)) (Q : G → Blocks G)
    (hq : ∀ g, Ready F N g (Q g)) (hc : ∀ g, Covers T k (Q g)) (l : Finset G) :
    ∃ R : Blocks G, Covers T k R ∧
      (∀ D : Finset G, ∀ᶠ (s : Finset G) in (R : Filter (Finset G)),
        s.card ≤ l.card * N ∧ (↑l : Set G) ⊆ Subgroup.closure (F ∪ (↑s : Set G)) ∧
          (l.Nonempty → ¬s ⊆ D)) ∧
      ∀ P : Finset G → Prop, validTest T (k+1) P → P ∅ →
        (∀ g ∈ l, ∀ᶠ t in (Q g : Filter (Finset G)), checkSub (k+1) P t) →
        ∀ᶠ t in (R : Filter (Finset G)), checkSub (k+1) P t := by
  induction l using Finset.induction_on with
  | empty =>
    refine ⟨(pure ∅ : Ultrafilter (Finset G)), ?_, ?_, ?_⟩
    · intro r hr P hp
      change checkSub r P ∅
      intro t ht _
      rw [Finset.subset_empty.mp ht]
      obtain ⟨s,hs⟩ := (hc 1 r hr P hp).exists
      exact hs ∅ (Finset.empty_subset _) (Nat.zero_le r)
    · intro D
      simp
    · intro P _ he _
      change checkSub (k+1) P ∅
      intro t ht _
      rwa [Finset.subset_empty.mp ht]
  | @insert g l hgl ih =>
    obtain ⟨R, hr, hb, hp⟩ := ih
    refine ⟨joinU (Q g) R, join_covers c (hc g) hr, ?_, ?_⟩
    · intro D
      apply ev_join.mpr
      filter_upwards [hq g D] with s hs
      filter_upwards [hb D] with t ht
      refine ⟨?_, ?_, fun _ h => hs.2.2 (Finset.subset_union_left.trans h)⟩
      · rw [Finset.card_insert_of_notMem hgl, Nat.succ_mul, Nat.add_comm]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs.1 ht.1)
      · rw [Finset.coe_insert, Finset.coe_union]
        refine Set.insert_subset ?_ ?_
        · exact Subgroup.closure_mono (Set.union_subset_union_right _ Set.subset_union_left) hs.2.1
        · exact ht.2.1.trans (Subgroup.closure_mono (Set.union_subset_union_right _ Set.subset_union_right))
    · intro P hP he h
      exact join_test c (hc g) hr le_rfl hP (h g (Finset.mem_insert_self _ _))
        (hp P hP he fun x hx => h x (Finset.mem_insert_of_mem hx))

end
end Poizat
