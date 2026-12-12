import K1810.Formation

set_option autoImplicit false
namespace K1810
variable {G H : Type} [Group G] [Group H]

theorem residual_le_ker (F : GroupClass) [Finite H] (f : G →* H)
    (hf : Function.Surjective f) (hg : F H) : residual F G ≤ f.ker :=
  sInf_le (show f.ker ∈ {N : Subgroup G | ∃ (L : Type) (_ : Group L) (_ : Finite L)
    (g : G →* L), Function.Surjective g ∧ F L ∧ g.ker = N} from
      ⟨H, inferInstance, inferInstance, f, hf, hg, rfl⟩)

theorem le_residual_of_map (F : GroupClass) (B : Subgroup G)
    (h : ∀ {L : Type} [Group L] [Finite L] (f : G →* L),
      Function.Surjective f → F L → B.map f = ⊥) : B ≤ residual F G := by
  apply le_sInf
  rintro _ ⟨L,inst,fin,f,hf,hg,rfl⟩
  exact (B.map_eq_bot_iff).mp (h f hf hg)

theorem refute_with (F : GroupClass) (hF : IsFittingFormation F)
    [Finite G] (U V B D : Subgroup G)
    (hu : U.IsSubnormal) (hv : V.IsSubnormal) (huv : U ⊔ V = ⊤)
    (hb : B ≤ residual F G) (hn : ¬ B ≤ D)
    (hx : (residual F U).map U.subtype ≤ D)
    (hy : (residual F V).map V.subtype ≤ D) : ¬ Question := by
  intro h
  rw [h F hF G U V hu hv huv] at hb
  exact hn (hb.trans (sup_le hx hy))

open scoped commutatorElement in
open Equiv Equiv.Perm in
theorem simple_perfect_exists :
    ∃ (T : Type) (_ : Group T) (_ : Finite T), IsSimpleGroup T ∧ Group.IsPerfect T := by
  let T := alternatingGroup (Fin 5)
  have hs : IsSimpleGroup T := alternatingGroup.isSimpleGroup (by simp)
  refine ⟨T, inferInstance, inferInstance, hs, ⟨?_⟩⟩
  have hn : (commutator T).Normal := inferInstance
  apply hn.eq_bot_or_eq_top.resolve_left
  intro he
  let s : T := ⟨swap 0 1 * swap 2 3, mem_alternatingGroup.mpr (by decide)⟩
  let t : T := ⟨swap 0 1 * swap 2 4, mem_alternatingGroup.mpr (by decide)⟩
  have hc : ⁅s,t⁆ ∈ commutator T := Subgroup.commutator_mem_commutator
    (Subgroup.mem_top s) (Subgroup.mem_top t)
  rw [he, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hc
  have hne : (s * t).val 2 ≠ (t * s).val 2 := by decide
  exact hne (congrArg (fun u : T => u.val 2) hc)

end K1810
