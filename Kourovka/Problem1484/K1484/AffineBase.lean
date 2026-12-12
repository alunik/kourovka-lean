import K1484.Data

/-! Affine transformations, changes of origin, and the translation words. -/
namespace K1484

@[ext] structure Aff {R : Type} [Ring R] (H : Subgroup Rˣ) where
  tr : R
  lin : H

namespace Aff

variable {R : Type} [Ring R] {H : Subgroup Rˣ}

@[simp] theorem valR_one : valR (1 : H) = 1 := rfl
@[simp] theorem valR_mul (a b : H) : valR (a * b) = valR a * valR b := rfl
@[simp] theorem valR_inv_mul (a : H) : valR a⁻¹ * valR a = 1 := by
  rw [← valR_mul, inv_mul_cancel, valR_one]
@[simp] theorem valR_mul_inv (a : H) : valR a * valR a⁻¹ = 1 := by
  rw [← valR_mul, mul_inv_cancel, valR_one]

theorem valR_injective : Function.Injective (valR (H := H)) := by
  intro a b h
  exact Subtype.ext (Units.ext h)

instance : One (Aff H) := ⟨⟨0, 1⟩⟩
instance : Mul (Aff H) := ⟨fun f g => ⟨f.tr + valR f.lin * g.tr, f.lin * g.lin⟩⟩
instance : Inv (Aff H) := ⟨fun g => ⟨-(valR g.lin⁻¹ * g.tr), g.lin⁻¹⟩⟩

@[simp] theorem one_tr : (1 : Aff H).tr = 0 := rfl
@[simp] theorem one_lin : (1 : Aff H).lin = 1 := rfl
@[simp] theorem mul_tr (f g : Aff H) : (f * g).tr = f.tr + valR f.lin * g.tr := rfl
@[simp] theorem mul_lin (f g : Aff H) : (f * g).lin = f.lin * g.lin := rfl
@[simp] theorem inv_tr (g : Aff H) : g⁻¹.tr = -(valR g.lin⁻¹ * g.tr) := rfl
@[simp] theorem inv_lin (g : Aff H) : g⁻¹.lin = g.lin⁻¹ := rfl

instance : Group (Aff H) where
  one_mul g := by apply Aff.ext <;> simp
  mul_one g := by apply Aff.ext <;> simp
  inv_mul_cancel g := by apply Aff.ext <;> simp
  mul_assoc f g h := by apply Aff.ext <;> simp [mul_add, mul_assoc, add_assoc]

def linHom : Aff H →* H where
  toFun := lin
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem linHom_apply (g : Aff H) : linHom g = g.lin := rfl

def trans (u : R) : Aff H := ⟨u, 1⟩
def pt (s : R) (a : H) (p : R) : Aff H := ⟨(1 - valR a) * s + p, a⟩

@[simp] theorem trans_tr (u : R) : (trans u : Aff H).tr = u := rfl
@[simp] theorem trans_lin (u : R) : (trans u : Aff H).lin = 1 := rfl
@[simp] theorem pt_tr (s : R) (a : H) (p : R) : (pt s a p).tr = (1 - valR a) * s + p := rfl
@[simp] theorem pt_lin (s : R) (a : H) (p : R) : (pt s a p).lin = a := rfl
@[simp] theorem trans_zero : (trans 0 : Aff H) = 1 := rfl
@[simp] theorem trans_mul (u v : R) : (trans u * trans v : Aff H) = trans (u + v) := by
  apply Aff.ext <;> simp
@[simp] theorem trans_inv (u : R) : (trans u : Aff H)⁻¹ = trans (-u) := by
  apply Aff.ext <;> simp

@[simp] theorem trans_pt (t s : R) (G : H) (u : R) :
    trans t * pt s G u = pt s G (t + u) := by
  apply Aff.ext <;> simp [add_left_comm]

@[simp] theorem conj_trans (g : Aff H) (u : R) :
    g * trans u * g⁻¹ = trans (valR g.lin * u) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Aff.ext <;> simp [add_comm]

theorem as_pt (s : R) (g : Aff H) : ∃ u, pt s g.lin u = g := by
  refine ⟨g.tr - (1 - valR g.lin) * s, ?_⟩
  apply Aff.ext <;> simp

/-- Multiplication on the right commutes with the linear left action. -/
def scale (e : R) : Aff H →* Aff H where
  toFun g := ⟨g.tr * e, g.lin⟩
  map_one' := by apply Aff.ext <;> simp
  map_mul' g h := by apply Aff.ext <;> simp [add_mul, mul_assoc]

@[simp] theorem scale_tr (e : R) (g : Aff H) : (scale e g).tr = g.tr * e := rfl
@[simp] theorem scale_lin (e : R) (g : Aff H) : (scale e g).lin = g.lin := rfl
@[simp] theorem scale_pt (e s : R) (G : H) (u : R) :
    scale e (pt s G u) = pt (s * e) G (u * e) := by
  apply Aff.ext <;> simp [add_mul, mul_assoc]

theorem scale_injective [IsDomain R] {e : R} (he : e ≠ 0) :
    Function.Injective (scale (H := H) e) := by
  intro g h eq
  apply Aff.ext
  · exact mul_right_cancel₀ he (congrArg Aff.tr eq)
  · simpa only [scale_lin] using congrArg Aff.lin eq

/-- Conjugate every input by the same translation. -/
def shift (s : R) : Aff H →* Aff H where
  toFun g := pt s g.lin g.tr
  map_one' := by apply Aff.ext <;> simp
  map_mul' g h := by
    apply Aff.ext
    · simp only [pt_tr, pt_lin, mul_tr, mul_lin, valR_mul]
      noncomm_ring
    · rfl

@[simp] theorem shift_tr (s : R) (g : Aff H) :
    (shift s g).tr = (1 - valR g.lin) * s + g.tr := rfl
@[simp] theorem shift_lin (s : R) (g : Aff H) : (shift s g).lin = g.lin := rfl

theorem shift_eq_conj (s : R) (g : Aff H) :
    shift s g = trans s * g * (trans s)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply Aff.ext
  · simp only [shift_tr, shift_lin, trans_lin, trans_tr, mul_tr, valR_one]
    noncomm_ring
  · simp

@[simp] theorem shift_trans (s u : R) : shift s (trans u : Aff H) = trans u := by
  apply Aff.ext <;> simp

end Aff
end K1484
