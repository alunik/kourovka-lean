import K1810.LayerDefs

set_option autoImplicit false
open scoped commutatorElement
open SemidirectProduct
namespace K1810

variable {T I : Type} [Group T]

theorem factor_normal (i : I) : (factor T i).Normal := by
  constructor
  intro f hf g j hj
  simp [Pi.mul_apply, (mem_factor f i).mp hf j hj]

theorem factor_exists (i : I) (t : T) : ∃ f ∈ factor T i, f i = t := by
  classical
  refine ⟨fun j => if j = i then t else 1, ?_, by simp⟩
  intro j hj
  simp [hj]

theorem factor_injective (T : Type) [Group T] [Nontrivial T] :
    Function.Injective (factor T (I := I)) := by
  intro i j h
  by_contra hij
  obtain ⟨t,ht⟩ := exists_ne (1 : T)
  obtain ⟨f,hf,hfi⟩ := factor_exists i t
  rw [h] at hf
  exact ht (hfi.symm.trans ((mem_factor f j).mp hf i hij))

theorem factor_single [DecidableEq I] (i : I) :
    (MonoidHom.mulSingle (fun _ : I => T) i).range = factor T i := by
  ext f
  constructor
  · rintro ⟨t,rfl⟩ j hj
    simp [hj]
  · intro hf
    refine ⟨f i, ?_⟩
    funext j
    by_cases hji : j = i
    · subst j; simp
    · simp [hji, (mem_factor f i).mp hf j hji]

theorem factor_map_eval (i : I) :
    (factor T i).map (Pi.evalMonoidHom (fun _ : I => T) i) = ⊤ := by
  rw [eq_top_iff]
  intro t _
  obtain ⟨f,hf,hft⟩ := factor_exists i t
  exact ⟨f,hf,hft⟩

theorem simple_vert [IsSimpleGroup T] [Group.IsPerfect T] : Vert (⊤ : Subgroup T) := by
  refine ⟨.top, top_ne_bot, Subgroup.commutator_eq_self, ?_⟩
  intro A B hA hB hlt hlt'
  have ha := (hA.eq_bot_or_top_of_isSimpleGroup inferInstance).resolve_right hlt.ne
  have hb := (hB.eq_bot_or_top_of_isSimpleGroup inferInstance).resolve_right hlt'.ne
  rw [ha,hb,sup_idem]
  exact bot_ne_top

theorem perfect_map_bot {G H : Type} [Group G] [Group H] [Group.IsSolvable H]
    {I : Subgroup G} (hi : Vert I) (f : G →* H) : I.map f = ⊥ := by
  by_contra hne
  have hnn : Nontrivial (I.map f) := (I.map f).nontrivial_iff_ne_bot.mpr hne
  have hperf : Group.IsPerfect (I.map f) := by
    rw [Subgroup.isPerfect_iff, ← Subgroup.map_commutator, hi.2.2.1]
  exact Group.IsPerfect.not_isSolvable (I.map f) inferInstance

theorem inl_subn {N H : Type} [Group N] [Group H] {φ : H →* MulAut N} :
    (inl : N →* N ⋊[φ] H).range.IsSubnormal := by
  rw [range_inl_eq_ker_rightHom]
  exact Subgroup.Normal.isSubnormal inferInstance

end K1810
