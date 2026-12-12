import K1810.LayerElementary
import K1810.Vertex
import K1810.ModelAct
import K1810.VertexAct

set_option autoImplicit false
open SemidirectProduct
namespace K1810

section Factor
variable {T I : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem vert_factor (i : I) : Vert (factor T i) := by
  classical
  let f := MonoidHom.mulSingle (fun _ : I => T) i
  have hf : Function.Injective f := by
    intro x y h
    simpa [f] using congrFun h i
  have hmap : (⊤ : Subgroup T).map f = factor T i := by
    rw [Subgroup.map_top, factor_single]
  have hs : f.range.IsSubnormal := by
    rw [← Subgroup.map_top, hmap]
    exact (factor_normal i).isSubnormal
  rw [← hmap]
  exact (vert_map_iff f hf hs _).mpr simple_vert

theorem Vert.eq_factor {A : Subgroup (I → T)} (hA : Vert A) :
    ∃ i : I, A = factor T i := by
  obtain ⟨a,ha,hne⟩ := A.bot_or_exists_ne_one.resolve_left hA.2.1
  obtain ⟨i,hi⟩ : ∃ i : I, a i ≠ 1 := by
    by_contra! h
    exact hne (funext h)
  let f := Pi.evalMonoidHom (fun _ : I => T) i
  have hf : Function.Surjective f := fun t => ⟨fun _ => t,rfl⟩
  have hne' : A.map f ≠ ⊥ := by
    intro h
    exact hi ((A.map_eq_bot_iff.mp h) ha)
  have he := ((hA.1.map hf).eq_bot_or_top_of_isSimpleGroup inferInstance).resolve_left hne'
  exact ⟨i,hA.map_inj (vert_factor i) f hne' (he.trans (factor_map_eval i).symm)⟩
end Factor

theorem Vert.eq_inl_factor {T I P : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    [Group P] {φ : P →* MulAut (I → T)}
    {A : Subgroup ((I → T) ⋊[φ] P)} (hA : Vert A) (hbot : A.map rightHom = ⊥) :
    ∃ i : I, A = (factor T i).map inl := by
  have hl : A ≤ (inl : (I → T) →* (I → T) ⋊[φ] P).range := by
    rw [range_inl_eq_ker_rightHom]
    exact A.map_eq_bot_iff.mp hbot
  obtain ⟨i,hi⟩ := (hA.comap_of_injective _ inl_injective hl).eq_factor
  exact ⟨i, by rw [← hi, Subgroup.map_comap_eq_self hl]⟩

variable {T Λ E P : Type} [Group T] [Group P] [MulAction P Λ] [MulAction P E]
variable [IsSimpleGroup T] [Group.IsPerfect T]

def lower (T : Type) [Group T] (C : Graph Λ E P) (z : E × T) : Subgroup (W T C) :=
  (factor T z).map inl

def middle (T Λ P : Type) [Group T] [Group P] [MulAction P Λ] (i : Λ) :
    Subgroup (Mid T Λ P) := (factor T i).map inl

theorem lower_vert (C : Graph Λ E P) (z : E × T) : Vert (lower T C z) :=
  (vert_map_iff _ inl_injective inl_subn _).mpr (vert_factor z)

theorem middle_vert (P : Type) [Group P] [MulAction P Λ] (i : Λ) : Vert (middle T Λ P i) :=
  (vert_map_iff _ inl_injective inl_subn _).mpr (vert_factor i)

omit [Group.IsPerfect T] in
theorem lower_inj (C : Graph Λ E P) : Function.Injective (lower T C) :=
  fun _ _ h => factor_injective T (Subgroup.map_injective inl_injective h)

omit [Group.IsPerfect T] in
theorem middle_inj (P : Type) [Group P] [MulAction P Λ] :
    Function.Injective (middle T Λ P) :=
  fun _ _ h => factor_injective T (Subgroup.map_injective inl_injective h)

variable [Finite T] [Finite Λ] [Finite P] [Finite E]

noncomputable def upper (T : Type) [Group T] [IsSimpleGroup T] [Group.IsPerfect T] [Finite T]
    (C : Graph Λ E P) (i : Λ) : Subgroup (W T C) :=
  Classical.choose (vert_lift (rightHom : W T C →* Mid T Λ P)
    rightHom_surjective (middle_vert P i))

theorem upper_vert (C : Graph Λ E P) (i : Λ) : Vert (upper T C i) :=
  (Classical.choose_spec (vert_lift (rightHom : W T C →* Mid T Λ P)
    rightHom_surjective (middle_vert P i))).1

theorem upper_map (C : Graph Λ E P) (i : Λ) :
    (upper T C i).map rightHom = middle T Λ P i :=
  (Classical.choose_spec (vert_lift (rightHom : W T C →* Mid T Λ P)
    rightHom_surjective (middle_vert P i))).2

theorem upper_inj (T : Type) [Group T] [IsSimpleGroup T] [Group.IsPerfect T] [Finite T]
    (C : Graph Λ E P) : Function.Injective (upper T C) := by
  intro i j h
  apply middle_inj (T := T) P
  rw [← upper_map C, ← upper_map C, h]

theorem Vert.wreath_cases [Group.IsSolvable P] {C : Graph Λ E P} {A : Subgroup (W T C)}
    (hA : Vert A) : (∃ z, A = lower T C z) ∨ (∃ i, A = upper T C i) := by
  by_cases hb : A.map rightHom = ⊥
  · exact Or.inl (hA.eq_inl_factor hb)
  have hma := hA.map _ rightHom_surjective hb
  obtain ⟨i,hi⟩ := hma.eq_inl_factor (perfect_map_bot hma rightHom)
  exact Or.inr ⟨i,hA.map_inj (upper_vert C i) _ hb (hi.trans (upper_map C i).symm)⟩

theorem act_upper {C : Graph Λ E P} (g : W T C) (i : Λ) :
    act g (upper T C i) = upper T C (g.right.right • i) := by
  have hm : (act g (upper T C i)).map rightHom = middle T Λ P (g.right.right • i) := by
    rw [act_map, upper_map]
    exact act_axis_mid g.right i
  refine (vert_act (upper_vert C i) g).map_inj (upper_vert C _) rightHom ?_ ?_
  · rw [hm]
    exact (middle_vert P _).2.1
  · rw [hm,upper_map]

end K1810
