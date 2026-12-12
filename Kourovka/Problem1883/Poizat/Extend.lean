import Poizat.Pair

namespace Poizat
open Filter Set
open scoped Classical
noncomputable section
variable {G : Type*} {T : Tests G} {k : ℕ}

theorem join_zero (U : Blocks G) : joinU (pure ∅ : Ultrafilter (Finset G)) U = U := by
  apply Ultrafilter.ext
  intro s
  change {t : Finset G | ∅ ∪ t ∈ s} ∈ U ↔ s ∈ U
  simp

theorem zero_join (U : Blocks G) : joinU U (pure ∅ : Ultrafilter (Finset G)) = U := by
  apply Ultrafilter.ext
  intro s
  change {t : Finset G | t ∪ ∅ ∈ s} ∈ U ↔ s ∈ U
  simp

def extend (T : Tests G) (k : ℕ) (L : Set (Blocks G)) : Tests G :=
  fun r => if r = k+1 then L ∪ ⋃ a ∈ Finset.Icc 1 k,
     Set.image2 joinU (T a) (T (k+1-a)) else T r

theorem ext_old (L : Set (Blocks G)) {r : ℕ} (h : r ≤ k) :
    extend T k L r = T r := ite_eq_right (by omega)

theorem ext_new (L : Set (Blocks G)) : L ⊆ extend T k L (k+1) := by
  simp only [extend, ite_true]; exact subset_union_left

theorem extend_closed (c : Closed T k) {L : Set (Blocks G)} (hL : L.Finite)
    (hb : ∀ U ∈ L, ∀ᶠ t in (U : Filter (Finset G)), t.card ≤ k+1) :
    Closed (extend T k L) (k+1) := by
  constructor
  · intro r hr
    rcases Nat.eq_or_lt_of_le hr with rfl | lt
    · simp only [extend, ite_true]
      refine hL.union (Set.Finite.biUnion (Finset.finite_toSet _) ?_)
      intro a ha
      have ha' := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
      exact (c.fin a ha'.2).image2 _ (c.fin _ (by omega))
    · rw [ext_old L (by omega : r ≤ k)]
      exact c.fin _ (by omega)
  · intro r hr
    rcases Nat.eq_or_lt_of_le hr with rfl | lt
    · simp only [extend, ite_true]
      rintro U (h | h)
      · exact hb U h
      obtain ⟨a, hmem⟩ := Set.mem_iUnion.mp h
      obtain ⟨ha, h⟩ := Set.mem_iUnion.mp hmem
      rw [Finset.mem_Icc] at ha
      obtain ⟨V, hv, W, hw, rfl⟩ := h
      apply ev_join.mpr
      filter_upwards [c.bound a ha.2 V hv] with s hs
      filter_upwards [c.bound _ (by omega) W hw] with t ht
      exact (Finset.card_union_le s t).trans (by omega)
    · rw [ext_old L (by omega : r ≤ k)]
      exact c.bound _ (by omega)
  · rw [ext_old L (Nat.zero_le k), c.zero]
  · intro a b hab U hu V hv
    by_cases ha : a = 0
    · subst a
      rw [ext_old L (Nat.zero_le k), c.zero, Set.mem_singleton_iff] at hu
      rwa [hu, join_zero, zero_add]
    by_cases hb' : b = 0
    · subst b
      rw [ext_old L (Nat.zero_le k), c.zero, Set.mem_singleton_iff] at hv
      rwa [hv, zero_join, add_zero]
    rw [ext_old L (by omega : a ≤ k)] at hu
    rw [ext_old L (by omega : b ≤ k)] at hv
    by_cases he : a+b = k+1
    · rw [he]
      simp only [extend, ite_true]
      refine Or.inr (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr (by omega), ?_⟩⟩)
      rw [show k+1-a = b by omega]
      exact Set.mem_image2_of_mem hu hv
    · rw [ext_old L (by omega : a+b ≤ k)]
      exact c.prod _ _ (by omega) _ hu _ hv

theorem join_covers (c : Closed T (k+1)) {U V : Blocks G} (hu : Covers T k U)
    (hv : Covers T k V) : Covers T k (joinU U V) := by
  intro r hr P h
  exact join_test c hu hv (by omega : r ≤ k+1) h (hu _ hr P h) (hv _ hr P h)

theorem cov_zero {U : Blocks G} (h0 : T 0 = {(pure ∅ : Ultrafilter (Finset G))}) :
    Covers T 0 U := by
  intro r hr P hp
  obtain rfl := Nat.eq_zero_of_le_zero hr
  have h : P ∅ := hp (pure ∅ : Ultrafilter (Finset G)) (by simp [h0])
  exact Eventually.of_forall fun s t _ ht => (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)).symm ▸ h

end
end Poizat
