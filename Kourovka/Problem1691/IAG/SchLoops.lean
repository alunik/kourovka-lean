/-
Copyright (c) 2021 David Wärn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Wärn
-/
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
An explicit version of the Nielsen–Schreier basis. The action groupoid
and the lifting argument below are adapted from David Wärn's proofs in
Mathlib.GroupTheory.FreeGroup.NielsenSchreier. The given basis of the
ambient group is retained, and the conclusion tracks its loops at the root.
-/
set_option autoImplicit false
noncomputable section

universe u

namespace IAG.Sch
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver
open IsFreeGroupoid IsFreeGroupoid.SpanningTree
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- Use the prescribed ambient basis in the action category. -/
@[instance_reducible] def freeAction {G A I : Type u} [Group G] [MulAction G A] (b₀ : FreeGroupBasis I G) :
    IsFreeGroupoid (ActionCategory G A) where
  quiverGenerators :=
    ⟨fun a b => { e : I // b₀ e • a.back = b.back }⟩
  of := fun (e : Subtype _) => ⟨b₀ e, e.property⟩
  unique_lift := by
    intro X _ f
    let f' : I → (A → X) ⋊[mulAutArrow] G := fun e =>
      ⟨fun b ↦ (@f (Functor.elementsMk _ () _) (Functor.elementsMk _ () b) ⟨e, smul_inv_smul _ b⟩),
        b₀ e⟩
    rcases (show ∃! φ : G →* (A → X) ⋊[mulAutArrow] G, ∀ i, φ (b₀ i) = f' i from by
      simpa only [funext_iff] using! b₀.lift.symm.bijective.existsUnique f') with ⟨F', hF', uF'⟩
    refine ⟨uncurry F' ?_, ?_, ?_⟩
    · suffices SemidirectProduct.rightHom.comp F' = MonoidHom.id _ by
        exact DFunLike.ext_iff.mp this
      apply b₀.ext_hom _ _ (fun x ↦ ?_)
      rw [MonoidHom.comp_apply, hF']
      rfl
    · intro a b e
      induction a with | mk a
      induction b with | mk b
      induction e with | mk e h
      change A at a b
      change b₀ e • a = b at h
      change (F' (b₀ _)).left _ = _
      rw [hF']
      cases inv_smul_eq_iff.mpr h.symm
      rfl
    · intro E hE
      have : curry E = F' := by
        apply uF'
        intro e
        ext
        · convert! hE _ _ _
          rfl
        · rfl
      apply Functor.hext
      · intro
        apply Unit.ext
      · refine ActionCategory.cases ?_
        intros
        simp only [← this, uncurry_map, curry_apply_left, coe_back, homOfPair_hom]
        rfl

section
variable {G : Type u} [Groupoid.{u} G] [IsFreeGroupoid G]
  (T : WideSubquiver (Symmetrify <| Generators G)) [Arborescence T]

abbrev base : G := show T from root T

abbrev baseGen : Generators G := (show G from base T)

theorem loop_end (x : End (base T)) : loopOfHom T x.asHom = x := by
  let p : base T ⟶ base T := treeHom T (base T)
  have hp : p = 𝟙 (base T) := treeHom_root T
  change End.of (p ≫ x.asHom ≫ inv p) = x
  simp only [hp, IsIso.inv_id, Category.id_comp, Category.comp_id]

abbrev idx := ((wideSubquiverEquivSetTotal <| wideSubquiverSymmetrify T)ᶜ : Set _)

open scoped Classical in
def endBasis : FreeGroupBasis (idx T) (End (base T)) :=
  FreeGroupBasis.ofUniqueLift ((wideSubquiverEquivSetTotal <| wideSubquiverSymmetrify T)ᶜ : Set _)
    (fun e => loopOfHom T (of e.val.hom))
    (by
      intro X _ f
      let f' : Labelling (Generators G) X := fun a b e =>
        if h : e ∈ wideSubquiverSymmetrify T a b then 1 else f ⟨⟨a, b, e⟩, h⟩
      rcases unique_lift f' with ⟨F', hF', uF'⟩
      refine ⟨(SingleObj.toEnd X).symm.toMonoidHom.comp (F'.mapEnd _), ?_, ?_⟩
      · suffices ∀ {x y} (q : x ⟶ y), F'.map (loopOfHom T q).asHom = (F'.map q : X) by
          rintro ⟨⟨a, b, e⟩, h⟩
          dsimp
          rw [toEnd_symm_apply]
          erw [F'.mapEnd_apply_asHom]
          rw [this, hF']
          apply dite_eq_right h
        intro x y q
        suffices ∀ {a} (p : Path (root T) a), F'.map (homOfPath T p) = 1 by
          simp only [this, treeHom, comp_as_mul, inv_as_inv, loopOfHom, inv_one, mul_one,
            one_mul, Functor.map_inv, Functor.map_comp]
        intro a p
        induction p with
        | nil => rw [homOfPath, F'.map_id, id_as_one]
        | cons p e ih =>
          rw [homOfPath, F'.map_comp, comp_as_mul, ih, mul_one]
          rcases e with ⟨e | e, eT⟩
          · rw [hF']
            exact dite_eq_left (Or.inl eT)
          · rw [F'.map_inv, inv_as_inv, inv_eq_one, hF']
            exact dite_eq_left (Or.inr eT)
      · intro E hE
        ext x
        suffices (functorOfMonoidHom T E).map x.asHom = F'.map x.asHom by
          exact (congrArg E (loop_end T x)).symm.trans this
        congr
        apply uF'
        intro a b e
        change E (loopOfHom T _) = dite _ _ _
        split_ifs with h
        · simp [loopOfHom_eq_id T e h]
        · exact hE ⟨⟨a, b, e⟩, h⟩)

theorem endBasis_loop (e : Quiver.Hom (V := Generators G) (baseGen T) (baseGen T))
    (hne : End.of (of e) ≠ 1) : ∃ i, endBasis T i = End.of (of e) := by
  have hloop : loopOfHom T (of e) = End.of (of e) := loop_end T (End.of (of e))
  have hn : e ∉ wideSubquiverSymmetrify T (baseGen T) (baseGen T) := by
    intro h
    exact hne (hloop.symm.trans (loopOfHom_eq_id T e h))
  let i : idx T := ⟨⟨_, _, e⟩, hn⟩
  refine ⟨i, ?_⟩
  change FreeGroup.lift (fun j : idx T => loopOfHom T (of j.val.hom)) (FreeGroup.of i) = _
  rw [FreeGroup.lift_apply_of]
  exact hloop

end
end IAG.Sch
