import K544.Actor
import K544.Base
import K544.Differences
import K544.Fresh
import K544.Separation

/-! Each proposed indispensable summand misses one of two possible
extensions of the law distinguishing it from the remaining summands. -/
namespace K544

theorem detectors : Supply := by
  intro k hk
  obtain ⟨H, gH, ftH, ⟨A⟩⟩ := makeActor k hk
  obtain ⟨K, gK, ⟨L⟩⟩ := makeLayer A
  exact ⟨K, gK, getDetect hk A L⟩

theorem closed_inter {S : Set (Set Word)} (hs : ∀ U ∈ S, IsTheory U) :
    IsTheory (⋂₀ S) := by
  intro w h U hu
  apply hs U hu w
  intro G _ hm
  exact h G (fun x hx => hm x (Set.sInter_subset_of_mem hu hx))

theorem removable {S : Set (Set Word)} (hs : ∀ U ∈ S, IsTheory U ∧ Indecomposable U)
    (hjoin : ⋂₀ S = parcel) (U : Set Word) (hu : U ∈ S) : ⋂₀ (S \ {U}) = parcel := by
  have hsub : parcel ⊆ ⋂₀ (S \ {U}) :=
    hjoin ▸ Set.sInter_subset_sInter (show S \ {U} ⊆ S from Set.sdiff_subset)
  have hU : parcel ⊆ U := hjoin ▸ Set.sInter_subset_of_mem hu
  have hT : IsTheory (⋂₀ (S \ {U})) := closed_inter (fun T ht => (hs T ht.1).1)
  refine Set.Subset.antisymm ?_ hsub
  intro f hf
  by_contra hfail
  obtain ⟨n,hn⟩ := fresh detectors _ hT f hf hfail
  have bad : ∀ i, (i = 2*n+1 ∨ i = 2*n+2) → Mute U i → False := by
    intro i hi hm
    obtain ⟨a,w,ha,hw,hne⟩ := hn i hi
    apply hne
    rw [← hjoin]
    intro T ht
    by_cases heq : T = U
    · subst T
      exact hm a w hw
    · have hat : a ∈ T := ha T ⟨ht, heq⟩
      apply (hs T ht).1
      intro G _ hG g
      simp [cmt, hG a hat g]
  rcases either_mute U (hs U hu).1 hU (hs U hu).2 n with hl | hr
  · exact bad _ (Or.inl rfl) hl
  · exact bad _ (Or.inr rfl) hr

/-- Negative answer to Kourovka 5.44. -/
theorem answer : ¬ Question := by
  intro h
  obtain ⟨S,hs,hjoin,hdel⟩ := h parcel parcel_closed
  rcases S.eq_empty_or_nonempty with hem | ⟨U,hu⟩
  · subst S
    exact parcel_ne detectors (by simpa using hjoin.symm)
  · exact hdel U hu (removable hs hjoin U hu)

end K544
