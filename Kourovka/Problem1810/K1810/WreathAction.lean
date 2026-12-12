import K1810.Layer

set_option autoImplicit false
namespace K1810
open SemidirectProduct

variable {T Λ E P : Type} [Group T] [Group P] [MulAction P Λ] [MulAction P E]
variable {C : Graph Λ E P}

theorem act_lower (g : W T C) (z : E × T) :
    act g (lower T C z) = lower T C (actZ C g.right z) :=
  act_axis_low g z

section Edge
variable {e : E}

theorem act_src (hne : C.src e ≠ C.dst e) (t : T) {g : W T C} {u : Λ → T}
    (hu : u ∈ factor T (C.src e)) (h : (inl u : Mid T Λ P) = g.right) :
    act g (lower T C (e,t)) = lower T C (e,u (C.src e) * t) := by
  rw [act_lower, ← h]
  simp [actZ, hu _ hne.symm]

theorem act_dst (hne : C.src e ≠ C.dst e) (t : T) {g : W T C} {u : Λ → T}
    (hu : u ∈ factor T (C.dst e)) (h : (inl u : Mid T Λ P) = g.right) :
    act g (lower T C (e,t)) = lower T C (e,t * (u (C.dst e))⁻¹) := by
  rw [act_lower, ← h]
  simp [actZ, hu _ hne]
end Edge

variable [IsSimpleGroup T] [Group.IsPerfect T] [Finite T] [Finite Λ] [Finite P] [Finite E]

theorem upper_proj {i : Λ} {g : W T C} (hg : g ∈ upper T C i) :
    ∃ u ∈ factor T i, (inl u : Mid T Λ P) = g.right := by
  have h : rightHom g ∈ (upper T C i).map rightHom := ⟨g,hg,rfl⟩
  rw [upper_map] at h
  exact h

theorem upper_preimage (C : Graph Λ E P) {i : Λ} {u : Λ → T} (hu : u ∈ factor T i) :
    ∃ g ∈ upper T C i, (inl u : Mid T Λ P) = g.right := by
  have h : (inl u : Mid T Λ P) ∈ middle T Λ P i := ⟨u,hu,rfl⟩
  rw [← upper_map C] at h
  obtain ⟨g,hg,he⟩ := h
  exact ⟨g,hg,he.symm⟩

theorem moves_wreath [Group.IsSolvable P] {B I : Subgroup (W T C)}
    (hb : Vert B) (hi : Vert I) (hm : Moves I B) :
    ∃ e t, B = lower T C (e,t) ∧
      (I = upper T C (C.src e) ∨ I = upper T C (C.dst e)) := by
  obtain ⟨g,hg,hg'⟩ := hm
  rcases hi.wreath_cases with ⟨z,rfl⟩ | ⟨i,rfl⟩
  · obtain ⟨u,_,rfl⟩ := hg
    exfalso
    apply hg'
    rcases hb.wreath_cases with ⟨z',rfl⟩ | ⟨j,rfl⟩
    · simp [act_lower]
    · simp [act_upper]
  obtain ⟨u,hu,hproj⟩ := upper_proj hg
  rcases hb.wreath_cases with ⟨⟨e,t⟩,rfl⟩ | ⟨j,rfl⟩
  · refine ⟨e,t,rfl,?_⟩
    by_cases hs : C.src e = i
    · exact Or.inl (congrArg _ hs.symm)
    by_cases hd : C.dst e = i
    · exact Or.inr (congrArg _ hd.symm)
    apply False.elim
    apply hg'
    rw [act_lower, ← hproj]
    simp [actZ, hu _ hs, hu _ hd]
  · exfalso
    apply hg'
    rw [act_upper, ← hproj]
    simp

variable {e : E}

theorem orb_src (hne : C.src e ≠ C.dst e) (t : T) :
    orb (upper T C (C.src e)) (lower T C (e,t)) =
      Set.range (fun s => lower T C (e,s)) := by
  ext A
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨u,hu,h⟩ := upper_proj hg
    exact ⟨_,(act_src hne t hu h).symm⟩
  · rintro ⟨s,rfl⟩
    obtain ⟨u,hu,he⟩ := factor_exists (C.src e) (s * t⁻¹)
    obtain ⟨g,hg,h⟩ := upper_preimage C hu
    exact ⟨g,hg,by rw [act_src hne t hu h, he, inv_mul_cancel_right]⟩

theorem orb_dst (hne : C.src e ≠ C.dst e) (t : T) :
    orb (upper T C (C.dst e)) (lower T C (e,t)) =
      Set.range (fun s => lower T C (e,s)) := by
  ext A
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨u,hu,h⟩ := upper_proj hg
    exact ⟨_,(act_dst hne t hu h).symm⟩
  · rintro ⟨s,rfl⟩
    obtain ⟨u,hu,he⟩ := factor_exists (C.dst e) (s⁻¹ * t)
    obtain ⟨g,hg,h⟩ := upper_preimage C hu
    refine ⟨g,hg,?_⟩
    rw [act_dst hne t hu h, he, mul_inv_rev, inv_inv, mul_inv_cancel_left]

theorem partner_src_dst (hne : C.src e ≠ C.dst e) (t : T) :
    Partner (lower T C (e,t)) (upper T C (C.src e)) (upper T C (C.dst e)) := by
  refine ⟨(orb_src hne t).trans (orb_dst hne t).symm, ?_⟩
  rw [orb_src hne t]
  rintro _ ⟨s,rfl⟩ g hg k hk
  obtain ⟨u,hu,h⟩ := upper_proj hg
  obtain ⟨v,hv,h'⟩ := upper_proj hk
  rw [act_dst hne _ hv h', act_src hne _ hu h, act_src hne _ hu h,
    act_dst hne _ hv h', mul_assoc]

theorem moves_src (hne : C.src e ≠ C.dst e) (t : T) :
    Moves (upper T C (C.src e)) (lower T C (e,t)) := by
  obtain ⟨s,hs⟩ := exists_ne t
  have hm : lower T C (e,s) ∈ orb (upper T C (C.src e)) (lower T C (e,t)) := by
    rw [orb_src hne t]
    exact ⟨s,rfl⟩
  obtain ⟨g,hg,h⟩ := hm
  refine ⟨g,hg,fun he => hs ?_⟩
  exact congrArg Prod.snd (lower_inj C (h.symm.trans he))

end K1810
