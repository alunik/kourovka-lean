import K1252.Perm

/-!
Right-acting automorphisms of a chain and their wreath product with an arbitrary
lattice-ordered group. Multiplication follows the order of path traversal.
-/
set_option autoImplicit false
noncomputable section
namespace K1252.Fiber

variable {D : Type} [LinearOrder D]

@[ext] structure Wreath (D : Type) [LinearOrder D] (G : Type) where
  base : Perm D
  label : D → G

namespace Wreath
variable {G : Type}

instance [Group G] : Group (Wreath D G) where
  one := ⟨1, fun _ => 1⟩
  mul g h := ⟨g.base * h.base, fun v => g.label v * h.label (act v g.base)⟩
  inv g := ⟨g.base⁻¹, fun v => (g.label (act v g.base⁻¹))⁻¹⟩
  mul_assoc g h k := Wreath.ext (mul_assoc _ _ _) (funext fun v => mul_assoc _ _ _)
  one_mul g := Wreath.ext (one_mul _) (funext fun v => one_mul _)
  mul_one g := Wreath.ext (mul_one _) (funext fun v => mul_one _)
  inv_mul_cancel g := Wreath.ext (inv_mul_cancel _) (funext fun v => inv_mul_cancel _)

section Group
variable [Group G]

@[simp] theorem base_one : (1 : Wreath D G).base = 1 := rfl
@[simp] theorem label_one (v : D) : (1 : Wreath D G).label v = 1 := rfl
@[simp] theorem base_mul (g h : Wreath D G) : (g * h).base = g.base * h.base := rfl
@[simp] theorem label_mul (g h : Wreath D G) (v : D) :
    (g * h).label v = g.label v * h.label (act v g.base) := rfl
@[simp] theorem base_inv (g : Wreath D G) : g⁻¹.base = g.base⁻¹ := rfl
@[simp] theorem label_inv (g : Wreath D G) (v : D) :
    g⁻¹.label v = (g.label (act v g.base⁻¹))⁻¹ := rfl
end Group

variable [Lattice G]

instance : PartialOrder (Wreath D G) where
  le g h := ∀ v, act v g.base ≤ act v h.base ∧ (act v g.base = act v h.base → g.label v ≤ h.label v)
  le_refl _ _ := ⟨le_rfl, fun _ => le_rfl⟩
  le_trans _ _ _ h k v :=
    ⟨(h v).1.trans (k v).1, fun eq =>
      ((h v).2 (le_antisymm (h v).1 ((k v).1.trans eq.ge))).trans
        ((k v).2 (le_antisymm (k v).1 (eq.ge.trans (h v).1)))⟩
  le_antisymm _ _ h k := by
    have e := fun v => le_antisymm (h v).1 (k v).1
    exact Wreath.ext (perm_ext e)
      (funext fun v => le_antisymm ((h v).2 (e v)) ((k v).2 (e v).symm))

def join (g h : Wreath D G) : Wreath D G :=
  ⟨g.base ⊔ h.base, fun v =>
    if act v g.base < act v h.base then h.label v
    else if act v h.base < act v g.base then g.label v else g.label v ⊔ h.label v⟩

def meet (g h : Wreath D G) : Wreath D G :=
  ⟨g.base ⊓ h.base, fun v =>
    if act v g.base < act v h.base then g.label v
    else if act v h.base < act v g.base then h.label v else g.label v ⊓ h.label v⟩

instance : Lattice (Wreath D G) where
  sup := join
  le_sup_left g h v := by
    refine ⟨le_max_left _ _, ?_⟩
    simp only [join, act_sup]
    split_ifs <;> first | exact fun _ => le_rfl | exact fun _ => le_sup_left | grind
  le_sup_right g h v := by
    refine ⟨le_max_right _ _, ?_⟩
    simp only [join, act_sup]
    split_ifs <;> first | exact fun _ => le_rfl | exact fun _ => le_sup_right | grind
  sup_le g h k a b v := by
    refine ⟨max_le (a v).1 (b v).1, ?_⟩
    simp only [join, act_sup]
    split_ifs
    · intro eq; exact (b v).2 (by grind)
    · intro eq; exact (a v).2 (by grind)
    · intro eq; exact sup_le ((a v).2 (by grind)) ((b v).2 (by grind))
  inf := meet
  inf_le_left g h v := by
    refine ⟨min_le_left _ _, ?_⟩
    simp only [meet, act_inf]
    split_ifs <;> first | exact fun _ => le_rfl | exact fun _ => inf_le_left | grind
  inf_le_right g h v := by
    refine ⟨min_le_right _ _, ?_⟩
    simp only [meet, act_inf]
    split_ifs <;> first | exact fun _ => le_rfl | exact fun _ => inf_le_right | grind
  le_inf g h k a b v := by
    refine ⟨le_min (a v).1 (b v).1, ?_⟩
    simp only [meet, act_inf]
    split_ifs
    · intro eq; exact (a v).2 (by grind)
    · intro eq; exact (b v).2 (by grind)
    · intro eq; exact le_inf ((a v).2 (by grind)) ((b v).2 (by grind))

@[simp] theorem base_sup (g h : Wreath D G) : (g ⊔ h).base = g.base ⊔ h.base := rfl
@[simp] theorem base_inf (g h : Wreath D G) : (g ⊓ h).base = g.base ⊓ h.base := rfl

instance [Group G] [MulLeftMono G] : MulLeftMono (Wreath D G) where
  elim a _b _c h v :=
    ⟨(h (act v a.base)).1, fun e => mul_le_mul_right ((h (act v a.base)).2 e) (a.label v)⟩

instance [Group G] [MulRightMono G] : MulRightMono (Wreath D G) where
  elim a b c h v := by
    refine ⟨a.base.unop.monotone (h v).1, fun e => ?_⟩
    have he : act v b.base = act v c.base := a.base.unop.injective e
    change b.label v * a.label (act v b.base) ≤ c.label v * a.label (act v c.base)
    rw [he]
    exact mul_le_mul_left ((h v).2 he) _

end Wreath
end K1252.Fiber
