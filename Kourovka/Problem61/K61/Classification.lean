import K61.Core
import K61.Iso

namespace K61

universe u

/-- Construction theorem in the concrete model of an injective direct limit.
In particular no individual stage has to be weakly C-closed internally. -/
theorem classification (G : Type u) [Group G] :
    (LocFin G ∧ Weak G) ↔ ∃ D : Set (Subgroup G), Admissible D := by
  constructor
  · rintro ⟨hl, hw⟩
    let D := {H : Subgroup G | (H : Set G).Finite}
    refine ⟨D, ⟨fun _ hh => hh, ?_, ?_⟩, fun H hH => extension hl hw H hH⟩
    · intro g
      exact ⟨Subgroup.closure {g}, hl _ (Set.finite_singleton g),
        Subgroup.subset_closure (Set.mem_singleton g)⟩
    · intro H hH K hK
      have fin : ((H : Set G) ∪ K).Finite := Set.Finite.union hH hK
      exact ⟨Subgroup.closure _, hl _ fin, fun _ h => Subgroup.subset_closure (Or.inl h),
        fun _ h => Subgroup.subset_closure (Or.inr h)⟩
  · rintro ⟨D, hc, hd⟩
    constructor
    · intro s hs
      obtain ⟨H, hH, i⟩ := cover_finite hc hs
      exact (hc.1 H hH).subset ((Subgroup.closure_le _).mpr i)
    · apply weak_iff.mpr
      intro x h ho
      obtain ⟨A, hA, hx⟩ := hc.2.1 x
      obtain ⟨B, hB, hh⟩ := hc.2.1 h
      obtain ⟨H, hH, i, j⟩ := hc.2.2 _ hA _ hB
      obtain ⟨K, _, d⟩ := hd H hH
      obtain ⟨k, hk⟩ := ((diag_iff_sep _ _).mp d).2 ⟨x, i hx⟩ ⟨h, j hh⟩ ho
      exact ⟨k, hk⟩

/-- For a finite group it suffices to test its identity arrow. -/
theorem finite_case (G : Type u) [Group G] [Finite G] :
    Weak G ↔ Diag (⊤ : Subgroup G) ⊤ := by
  rw [weak_iff, diag_iff_sep]
  constructor
  · intro hs
    refine ⟨le_rfl, fun x h ho => ?_⟩
    obtain ⟨k, hk⟩ := hs _ _ ho
    exact ⟨⟨k, Subgroup.mem_top k⟩, hk⟩
  · intro hd x h ho
    obtain ⟨k, hk⟩ := hd.2 ⟨x, Subgroup.mem_top _⟩ ⟨h, Subgroup.mem_top _⟩ ho
    exact ⟨k, hk⟩

end K61
