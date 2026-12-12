import K1810.Act
set_option autoImplicit false
namespace K1810
variable {G : Type} [Group G] {I J X Y : Subgroup G}

private theorem overlap_three {A : Type} {s : Set A} {a b c d : A}
    (hs : Three s) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a ≠ b) (hcd : c ≠ d) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  obtain ⟨u,v,w,_,_,_,rfl⟩ := hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc hd
  grind

theorem in_normal_orb (hn : X.Normal) (h : J ∈ orb X I) (y : G) :
    act y J ∈ orb X (act y I) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨y*x*y⁻¹, hn.conj_mem x hx y, by rw [← act_mul, inv_mul_cancel_right, act_mul]⟩

/-- On a three-point orbit a block containing two points contains all three. -/
theorem three_le_orb (hn : X.Normal) (ht : Three (orb Y I)) (hne : I ≠ J)
    (hx : J ∈ orb X I) (hy : J ∈ orb Y I) : orb Y I ⊆ orb X I := by
  rintro _ ⟨y,hy',rfl⟩
  have hyi : act y I ∈ orb Y I := ⟨y,hy',rfl⟩
  have hyj : act y J ∈ orb Y I := orb_trans hy ⟨y,hy',rfl⟩
  have hn' : act y I ≠ act y J := fun e => hne (by
    simpa only [act_inv] using congrArg (act y⁻¹) e)
  have hh := in_normal_orb hn hx y
  rcases overlap_three ht (orb_self Y I) hy hyi hyj hne hn' with e|e|e|e
  · rw [← e]; exact orb_self .. 
  · exact orb_symm (e.symm ▸ hh : I ∈ orb X (act y I))
  · rw [← e]; exact hx
  · exact orb_trans hx (orb_symm (e.symm ▸ hh : J ∈ orb X (act y I)))

theorem orb_mono (h : X ≤ Y) (I : Subgroup G) : orb X I ⊆ orb Y I := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,h hx,rfl⟩

theorem join_orb (hx : X.Normal) (hs : X ⊔ Y = ⊤) (h : orb Y I ⊆ orb X I) :
    orb ⊤ I = orb X I := by
  refine Set.Subset.antisymm ?_ (orb_mono le_top _)
  rintro _ ⟨z,hz,rfl⟩
  rw [← hs] at hz
  obtain ⟨x,hx',y,hy',rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hz
  rw [act_mul]
  exact orb_trans (h ⟨y,hy',rfl⟩) ⟨x,hx',rfl⟩

theorem good_normal (X : Subgroup G) (hn : X.Normal) (h : Good G) : GoodIn X := by
  intro B I hb hi _ _ hm hi'
  obtain ⟨x,hx,hne⟩ := hi'
  obtain ⟨ht,hp⟩ := h B I hb hi le_top le_top hm ⟨x,Subgroup.mem_top _,hne⟩
  have he : orb X I = orb ⊤ I := Set.Subset.antisymm (orb_mono le_top _)
    (three_le_orb hn ht (Ne.symm hne) ⟨x,hx,rfl⟩ ⟨x,Subgroup.mem_top _,rfl⟩)
  rw [he]
  exact ⟨ht,hp⟩

end K1810
