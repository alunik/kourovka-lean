import K1810.Defs

set_option autoImplicit false
namespace K1810
variable {G H : Type} [Group G] [Group H]

@[simp] theorem act_one (I : Subgroup G) : act 1 I = I := by
  unfold act
  have hf : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G := by ext; simp
  rw [hf, Subgroup.map_id]

theorem act_mul (g h : G) (I : Subgroup G) : act (g*h) I = act g (act h I) := by
  unfold act
  rw [Subgroup.map_map]
  congr 1
  ext
  simp [mul_assoc]

theorem act_map (f : G →* H) (g : G) (I : Subgroup G) :
    (act g I).map f = act (f g) (I.map f) := by
  unfold act
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext
  simp

theorem act_inv (g : G) (I : Subgroup G) : act g⁻¹ (act g I) = I := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem orb_self (X I : Subgroup G) : I ∈ orb X I :=
  ⟨1, X.one_mem, act_one I⟩

theorem orb_trans {X I J K : Subgroup G} (h : J ∈ orb X I) (h' : K ∈ orb X J) :
    K ∈ orb X I := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := h'
  exact ⟨y*x, X.mul_mem hy hx, act_mul ..⟩

theorem orb_symm {X I J : Subgroup G} (h : J ∈ orb X I) : I ∈ orb X J := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨x⁻¹, X.inv_mem hx, act_inv ..⟩

theorem orb_eq {X I J : Subgroup G} (h : J ∈ orb X I) : orb X J = orb X I :=
  Set.Subset.antisymm (fun _ hk => orb_trans h hk) (fun _ hk => orb_trans (orb_symm h) hk)

end K1810
