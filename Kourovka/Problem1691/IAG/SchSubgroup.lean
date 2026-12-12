import IAG.SchLoops
import Mathlib.GroupTheory.FreeGroup.Reduce

noncomputable section
set_option autoImplicit false
universe u
namespace IAG.Sch
open CategoryTheory CategoryTheory.ActionCategory Quiver IsFreeGroupoid
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem vertexBasis {G : Type u} [Groupoid.{u} G] [IsFreeGroupoid G]
    [IsConnected G] (r : G) :
    ∃ (J : Type u) (b : FreeGroupBasis J (End r)),
      ∀ e : Quiver.Hom (V := Generators G) r r,
        End.of (of e) ≠ 1 → ∃ j, b j = End.of (of e) := by
  let r' : Symmetrify (Generators G) := r
  let : RootedConnected r' := generators_connected G r
  let T := geodesicSubtree r'
  exact ⟨idx T, endBasis T, endBasis_loop T⟩

theorem subBasis {G I : Type u} [Group G] (b : FreeGroupBasis I G) (H : Subgroup G) :
    ∃ (J : Type u) (c : FreeGroupBasis J H),
      ∀ i, b i ∈ H → ∃ j, (c j).val = b i := by
  let := freeAction (A := G ⧸ H) b
  let r := objEquiv G (G ⧸ H) ((1 : G) : G ⧸ H)
  obtain ⟨J, c, hc⟩ := vertexBasis r
  refine ⟨J, c.map (endMulEquivSubgroup H), ?_⟩
  intro i hi
  have he : b i ∈ MulAction.stabilizer G ((1 : G) : G ⧸ H) := by
    rw [MulAction.stabilizer_quotient]; exact hi
  let e : Quiver.Hom (V := Generators (ActionCategory G (G ⧸ H))) r r :=
    (show {a : I // b a • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)} from ⟨i, he⟩)
  have hne : End.of (of (G := ActionCategory G (G ⧸ H)) e) ≠ 1 := by
    intro h
    have hbi : b i = 1 := congrArg (fun z : End r => ((endMulEquivSubgroup H z).val : G)) h
    have ht := congrArg b.repr hbi
    rw [FreeGroupBasis.repr_apply_coe, map_one] at ht
    exact FreeGroup.of_ne_one i ht
  obtain ⟨j, hj⟩ := hc e hne
  refine ⟨j, ?_⟩
  rw [FreeGroupBasis.map_apply, hj]
  rfl

end IAG.Sch
