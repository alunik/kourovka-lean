import K148.Basic

/-! The quotient of increasing homeomorphisms by eventual identity. -/
noncomputable section
namespace K148

def eventuallyId : Subgroup (ℝ ≃o ℝ) where
  carrier := { g | ∃ a : ℝ, ∀ t : ℝ, a < t → g t = t }
  one_mem' := ⟨0, fun _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨a, ha⟩ ⟨c, hc⟩
    refine ⟨max a c, fun t ht => ?_⟩
    change g (h t) = t
    rw [hc t (lt_of_le_of_lt (le_max_right _ _) ht), ha t (lt_of_le_of_lt (le_max_left _ _) ht)]
  inv_mem' := by
    rintro g ⟨a, ha⟩
    refine ⟨a, fun t ht => ?_⟩
    change g.symm t = t
    exact g.symm_apply_eq.mpr (ha t ht).symm

instance eventuallyId_normal : eventuallyId.Normal where
  conj_mem := by
    rintro g ⟨a, ha⟩ h
    refine ⟨h a, fun t ht => ?_⟩
    change h (g (h.symm t)) = t
    rw [ha _ (h.lt_symm_apply.mpr ht), h.apply_symm_apply]

abbrev GermGroup := (ℝ ≃o ℝ) ⧸ eventuallyId
def germ : (ℝ ≃o ℝ) →* GermGroup := QuotientGroup.mk' eventuallyId

/-- Abstract rank two, with no choice of basis imposed on the isomorphism. -/
def FreePair (b : ℝ ≃o ℝ) : Prop :=
  Nonempty (Subgroup.closure ({germ T, germ b} : Set GermGroup) ≃* FreeGroup Bool)

end K148
