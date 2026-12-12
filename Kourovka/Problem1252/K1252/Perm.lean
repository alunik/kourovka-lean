import K1252.Basic

set_option autoImplicit false
noncomputable section
namespace K1252

abbrev Perm (D : Type) [LinearOrder D] := (D ≃o D)ᵐᵒᵖ
variable {D : Type} [LinearOrder D]
def act (x : D) (g : Perm D) : D := g.unop x
@[simp] theorem act_one (x : D) : act x 1 = x := rfl
@[simp] theorem act_mul (x : D) (g h : Perm D) :
    act x (g * h) = act (act x g) h := rfl
theorem act_inv (x : D) (g : Perm D) : act x g⁻¹ = g.unop.symm x := rfl
@[simp] theorem act_cancel (x : D) (g : Perm D) : act (act x g) g⁻¹ = x := by
  rw [← act_mul, mul_inv_cancel, act_one]
@[simp] theorem act_cancel' (x : D) (g : Perm D) : act (act x g⁻¹) g = x := by
  rw [← act_mul, inv_mul_cancel, act_one]
@[simp] theorem act_le {x y : D} {g : Perm D} : act x g ≤ act y g ↔ x ≤ y :=
  g.unop.le_iff_le
@[simp] theorem act_lt {x y : D} {g : Perm D} : act x g < act y g ↔ x < y :=
  g.unop.lt_iff_lt

theorem perm_ext {g h : Perm D} (he : ∀ x, act x g = act x h) : g = h :=
  MulOpposite.unop_injective (OrderIso.ext (funext he))

private def joinIso (f g : D ≃o D) : D ≃o D :=
  { toFun := fun x => f x ⊔ g x
    invFun := fun y => f.symm y ⊓ g.symm y
    left_inv := by
      intro x
      dsimp only
      apply le_antisymm
      · rcases le_total (f x) (g x) with h | h
        · rw [sup_eq_right.mpr h]; exact inf_le_of_right_le (g.symm_apply_apply x).le
        · rw [sup_eq_left.mpr h]; exact inf_le_of_left_le (f.symm_apply_apply x).le
      · apply le_inf
        · rw [← f.le_iff_le, f.apply_symm_apply]; exact le_sup_left
        · rw [← g.le_iff_le, g.apply_symm_apply]; exact le_sup_right
    right_inv := by
      intro x
      dsimp only
      apply le_antisymm
      · apply sup_le
        · rw [← f.symm.le_iff_le, f.symm_apply_apply]; exact inf_le_left
        · rw [← g.symm.le_iff_le, g.symm_apply_apply]; exact inf_le_right
      · rcases le_total (f.symm x) (g.symm x) with h | h
        · rw [inf_eq_left.mpr h, f.apply_symm_apply]; exact le_sup_left
        · rw [inf_eq_right.mpr h, g.apply_symm_apply]; exact le_sup_right
    map_rel_iff' := by
      intro x y
      change f x ⊔ g x ≤ f y ⊔ g y ↔ x ≤ y
      constructor
      · intro h
        rcases le_total (f y) (g y) with h' | h'
        · rw [sup_eq_right.mpr h'] at h
          exact g.le_iff_le.mp (le_sup_right.trans h)
        · rw [sup_eq_left.mpr h'] at h
          exact f.le_iff_le.mp (le_sup_left.trans h)
      · exact fun h => sup_le_sup (f.monotone h) (g.monotone h) }
instance permLattice : Lattice (D ≃o D)ᵐᵒᵖ where
  le f g := ∀ x, act x f ≤ act x g
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k x := (h x).trans (k x)
  le_antisymm _ _ h k := perm_ext fun x => le_antisymm (h x) (k x)
  sup f g := MulOpposite.op (joinIso f.unop g.unop)
  inf f g := MulOpposite.op (joinIso f.unop.symm g.unop.symm).symm
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h k x := sup_le (h x) (k x)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h k x := le_inf (h x) (k x)

theorem perm_le {g h : Perm D} : g ≤ h ↔ ∀ x, act x g ≤ act x h := Iff.rfl
@[simp] theorem act_sup (x : D) (g h : Perm D) :
    act x (g ⊔ h) = act x g ⊔ act x h := rfl
@[simp] theorem act_inf (x : D) (g h : Perm D) :
    act x (g ⊓ h) = act x g ⊓ act x h := rfl
instance permLeft : MulLeftMono (D ≃o D)ᵐᵒᵖ :=
  ⟨fun f {_ _} h x => h (act x f)⟩
instance permRight : MulRightMono (D ≃o D)ᵐᵒᵖ :=
  ⟨fun f {_ _} h x => f.unop.monotone (h x)⟩
end K1252
