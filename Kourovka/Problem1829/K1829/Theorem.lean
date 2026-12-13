import K1829.Assembly
import K1829.Split
import K1829.Converse

set_option autoImplicit false
namespace K1829

variable {F : GClass} {G : Type} [Group G]

/-- The conditions on the spectrum and commutation characterize membership. -/
theorem mem_iff_clean (h : Rules F) [Finite G] : F G ↔ Clean F G := by
  refine ⟨fun hg => image_clean h (trans_rule h) (seed_rule h) ?_, clean_mem h (allP h)⟩
  exact ⟨G,_,hg,MonoidHom.id G,Function.surjective_id⟩

theorem hereditary (h : Rules F) (hg : F G) (S : Subgroup G) : F S := by
  have : Finite G := h.finite hg
  exact (mem_iff_clean h).mpr (((mem_iff_clean h).mp hg).subgroup S)

/-- Affirmative answer to A. F. Vasil'ev's Kourovka Notebook problem 18.29. -/
theorem kourovka_18_29 (F : GClass) (h : Rules F) : Formation F := by
  constructor
  · intro G H _ _ f hs hg
    have : Finite G := h.finite hg
    have : Finite H := Finite.of_surjective f hs
    exact (mem_iff_clean h).mpr (image_clean h (trans_rule h) (seed_rule h)
      ⟨G,_,hg,f,hs⟩)
  · intro G _ _ N M _ _ hn hm
    let f := (QuotientGroup.mk' N).prod (QuotientGroup.mk' M)
    have hr := hereditary h (h.prod hn hm) f.range
    have hk := h.iso (QuotientGroup.quotientKerEquivRange f).symm hr
    have e : f.ker = N ⊓ M := by
      unfold f
      rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk']
    exact h.iso (QuotientGroup.quotientMulEquivOfEq e) hk

end K1829
