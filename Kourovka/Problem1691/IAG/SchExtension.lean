import IAG.Basic

/-! Extend an automorphism of the subgroup on a set of letters by the identity. -/
set_option autoImplicit false
noncomputable section
namespace IAG.Sch
open FreeGroup
universe u
variable {X : Type u}

/-- The standard basis identifies the subgroup on Y with the free group on Y. -/
def std (Y : Set X) : FreeGroup Y ≃* span Y :=
  (MonoidHom.ofInjective (FreeGroup.map_injective (f := (Subtype.val : Y → X))
    Subtype.val_injective)).trans (MulEquiv.subgroupCongr (by
      rw [FreeGroup.range_map, Subtype.range_val]; rfl))

theorem std_of {Y : Set X} (x : Y) : (std Y (of x)).val = of x.val := rfl

variable {Y : Set X} (a : span Y ≃* span Y)

open scoped Classical in
def extend : FreeGroup X →* FreeGroup X :=
  FreeGroup.lift (fun x => if h : x ∈ Y then (a (std Y (of ⟨x,h⟩))).val else of x)

theorem extend_out (x : X) (hx : x ∉ Y) : extend a (of x) = of x := by
  simp [extend, hx]

theorem extend_in (x : X) (hx : x ∈ Y) :
    extend a (of x) = (a (std Y (of ⟨x,hx⟩))).val := by
  simp [extend, hx]

theorem extend_apply (w : span Y) : extend a w.val = (a w).val := by
  have h : (extend a).comp ((span Y).subtype.comp (std Y).toMonoidHom) =
      (span Y).subtype.comp ((std Y).trans a).toMonoidHom := by
    apply FreeGroup.ext_hom
    intro x
    exact extend_in a x.val x.property
  obtain ⟨w, rfl⟩ := (std Y).surjective w
  exact DFunLike.congr_fun h w

theorem extend_left : (extend a.symm).comp (extend a) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro x
  rw [MonoidHom.comp_apply, MonoidHom.id_apply]
  by_cases hx : x ∈ Y
  · rw [extend_in a x hx, extend_apply, a.symm_apply_apply]
    exact std_of ⟨x,hx⟩
  · rw [extend_out a x hx, extend_out a.symm x hx]

theorem supported_extension :
    ∃ v : Aut X, Supp v Y ∧ ∀ x : Y, v (of x.val) = (a (std Y (of x))).val := by
  let v : Aut X := MonoidHom.toMulEquiv (extend a) (extend a.symm)
    (extend_left a) (extend_left a.symm)
  refine ⟨v, ⟨?_, extend_out a⟩, fun x => extend_in a x.val x.property⟩
  intro x hx
  change extend a (of x) ∈ span Y ∧ extend a.symm (of x) ∈ span Y
  rw [extend_in a x hx, extend_in a.symm x hx]
  exact ⟨(a _).property, (a.symm _).property⟩

end IAG.Sch
