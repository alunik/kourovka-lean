import K814.Change
import K814.Conjugate

namespace K814

/-- Express left translation in coordinates adapted to the subgroup. -/
theorem common_action : CommonAction := by
  intro A G _ _ n u w r s sr ss hu hw B C f hf
  obtain ⟨Q,hQ,hz⟩ := shift_aff sr hu hw B C f hf
  obtain ⟨e,he,hi⟩ := hQ.perm
  have ha : Aff e n := (funext he : ⇑e = Q).symm ▸ hQ
  have eq (z : IVec) : e (up z) = up (shift B C f z) := (he _).trans (hz _)
  obtain ⟨ρ,hr,grid⟩ := regular_action ss hw C
  obtain ⟨σ,hσ,app⟩ := hr.conj ha hi
  refine ⟨σ,hσ,?_⟩
  intro a z
  rw [app,eq,grid,← shift_regular B C f hf,← eq]
  exact e.symm_apply_apply _

end K814
