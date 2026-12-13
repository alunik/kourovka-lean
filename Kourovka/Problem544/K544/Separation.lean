import K544.Fixed
import K544.Sweep

/-! The paired marker argument for binary joins. -/
namespace K544

theorem paired_intersection (U : Set Word) (hT : IsTheory U) (hU : parcel ⊆ U) (n : ℕ) :
    (expanded U (2*n+1) : Set Word) ∩ (expanded U (2*n+2) : Set Word) = U := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (subset_expanded U _) (subset_expanded U _))
  rintro z ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
  obtain ⟨_,l,hl,hkill⟩ := swept (by omega) hx
  have hb := (swept (by omega) hy).1
  apply hT
  intro G _ hm f
  rw [ey G hm f]
  apply sweep_fixed f l y (base_cube hU hb hm f)
  · exact fun v hv => span_fixed n hU hy hb hm f v (hl v hv)
  · have e : f y = f x := (ey G hm f).symm.trans (ex G hm f)
    rw [sweep_eq f e l]
    exact hm _ (hU hkill) f

theorem either_mute (U : Set Word) (hT : IsTheory U) (hU : parcel ⊆ U)
    (hir : Indecomposable U) (n : ℕ) : Mute U (2*n+1) ∨ Mute U (2*n+2) := by
  rcases hir _ _ (expanded_closed U _) (expanded_closed U _)
    (paired_intersection U hT hU n) with h | h
  · exact Or.inl (h ▸ expanded_mute U (2*n+1))
  · exact Or.inr (h ▸ expanded_mute U (2*n+2))

end K544
