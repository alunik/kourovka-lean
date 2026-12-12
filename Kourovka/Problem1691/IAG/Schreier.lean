import IAG.SchSubgroup
import IAG.SchExtension
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.Logic.Equiv.Fintype

/-! Complete a finite restriction of a free-group automorphism inside a finite set. -/
set_option autoImplicit false
noncomputable section
namespace IAG
open FreeGroup
universe u
variable {X : Type u}

theorem complete (u0 : Aut X) (D Y : Set X) (hf : Y.Finite) (hD : D ⊆ Y)
    (hi : ∀ x ∈ D, u0 (of x) ∈ span Y) :
    ∃ v : Aut X, Supp v Y ∧ Ag v u0 D := by
  classical
  let b := (FreeGroupBasis.ofFreeGroup X).map u0
  obtain ⟨J, c, hc⟩ := Sch.subBasis b (span Y)
  have h : ∀ x : D, ∃ j : J, (c j).val = u0 (of x.val) :=
    fun x => hc x.val (hi x.val x.property)
  choose j hj using h
  have hjinj : Function.Injective j := by
    intro x y hxy
    apply Subtype.ext
    apply FreeGroup.of_injective
    apply u0.injective
    rw [← hj x, ← hj y, hxy]
  let e : Y ≃ J := Equiv.ofFreeGroupEquiv ((Sch.std Y).trans c.repr)
  let inc : D → Y := fun x => ⟨x.val, hD x.property⟩
  have hinc : Function.Injective inc :=
    fun _ _ he => Subtype.ext (congrArg (Subtype.val : Y → X) he)
  let : Finite D := (hf.subset hD).to_subtype
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair (fun x => e (inc x)) j
    (e.injective.comp hinc) hjinj
  let a : span Y ≃* span Y :=
    (Sch.std Y).symm.trans ((freeGroupCongr (e.trans p)).trans c.repr.symm)
  obtain ⟨v, hv, hv'⟩ := Sch.supported_extension a
  refine ⟨v, hv, ?_⟩
  intro x hx
  let d : D := ⟨x,hx⟩
  change v (of (inc d).val) = u0 (of d.val)
  rw [hv' (inc d)]
  change (c.repr.symm (freeGroupCongr (e.trans p)
    ((Sch.std Y).symm (Sch.std Y (of (inc d)))))).val = _
  rw [(Sch.std Y).symm_apply_apply]
  change (c (p (e (inc d)))).val = _
  rw [hp d]
  exact hj d

end IAG
