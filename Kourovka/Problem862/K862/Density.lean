import K862.Defs

/-! Restricting a finite list of exceptional subgroups to a given closed normal. -/
set_option autoImplicit false
open Set
universe u
namespace K862
variable {G : Type u} [Group G] [TopologicalSpace G]

private def restrictTo (H K : CN G) : CN G where
  grp := H.grp ⊓ K.grp
  normal := by
    let := H.normal
    let := K.normal
    infer_instance
  closed := H.closed.inter K.closed

theorem density_of_avoidance (ha : FiniteAvoidance G) : GenerationDensity G := by
  classical
  intro H S hS hlarge z hz
  refine mem_closure_iff.mpr ?_
  intro U hU hzu
  obtain ⟨C, F, hC, hmiss, hcover⟩ := ha U hU
  have hproper : ∀ L ∈ F.image (restrictTo H), L.grp < H.grp := by
    intro L hL
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hL
    change H.grp ⊓ K.grp < H.grp
    refine lt_of_le_not_ge inf_le_left ?_
    intro hle
    exact hmiss K hK ⟨z, (hle hz).2, hzu⟩
  obtain ⟨x, hx, hxC, hxF⟩ := hlarge C _ hC hproper
  by_contra hdisj
  have havoid : avoids U x := by
    intro y hy hyU
    exact hdisj ⟨y, hyU, x, hx, hy⟩
  obtain ⟨K, hK, hxK⟩ := hcover x havoid hxC
  exact hxF (restrictTo H K) (Finset.mem_image_of_mem _ hK) ⟨hS hx, hxK⟩

end K862
