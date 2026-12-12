import Bergman.Colour
import Bergman.Coordinates

set_option autoImplicit false
noncomputable section

namespace Bergman
open Tolstykh
open FreeGroup (of freeGroupCongr)
universe u
variable {X : Type u} (e : Board X ≃ X)

abbrev cell (i : X) (g : Γ) := of (e (.inl (i,g)))
abbrev rest (x : X) := of (e (.inr x))

def perm (n : ℕ) : Equiv.Perm X :=
  e.symm.trans ((Equiv.sumCongr (Equiv.prodCongr (Equiv.refl X)
    (Equiv.mulLeft (of n))) (Equiv.refl X)).trans e)

def S : Γ →* AutF X := FreeGroup.lift fun n => freeGroupCongr (perm e n)

theorem S_of (n : ℕ) : S e (of n) = freeGroupCongr (perm e n) :=
  FreeGroup.lift_apply_of

theorem S_step (n : ℕ) (i : X) (k : Γ) : S e (of n) (cell e i k) = cell e i (of n * k) := by
  simp [S_of, cell, freeGroupCongr, FreeGroup.map.of, perm]

theorem S_rest (n : ℕ) (x : X) : S e (of n) (rest e x) = rest e x := by
  simp [S_of, rest, freeGroupCongr, FreeGroup.map.of, perm]

theorem S_cell (i : X) : ∀ g : Γ, S e g (cell e i 1) = cell e i g := by
  apply walk
  · rw [map_one, MulAut.one_apply]
  · intro n g ih
    rw [map_mul, MulAut.mul_apply, ih, S_step]
  · intro n g ih
    apply (S e (of n)).injective
    rw [map_mul, map_inv, MulAut.mul_apply, MulAut.apply_inv_self, ih, S_step, mul_inv_cancel_left]

variable (h : ℕ → AutF X)
def Q : Γ →* AutF X := FreeGroup.lift fun n => h n * S e (of n)

theorem Q_of (n : ℕ) : Q e h (of n) = h n * S e (of n) :=
  FreeGroup.lift_apply_of

def D : FreeGroup X →* FreeGroup X := FreeGroup.lift fun x =>
  match e.symm x with
  | .inl (i, g) => Q e h g (cell e i 1)
  | .inr b => rest e b

theorem D_cell (i : X) (g : Γ) : D e h (cell e i g) = Q e h g (cell e i 1) := by
  simp only [D, cell, FreeGroup.lift_apply_of, e.symm_apply_apply]

theorem D_one (i : X) : D e h (cell e i 1) = cell e i 1 := by
  rw [D_cell, map_one, MulAut.one_apply]

theorem D_rest (b : X) : D e h (rest e b) = rest e b := by
  simp only [D, rest, FreeGroup.lift_apply_of, e.symm_apply_apply]

variable {r : X → X → Prop} (hr : ∀ n, Ready e r (h n))
include hr in
theorem D_eq (n : ℕ) (w : FreeGroup X) :
    D e h (S e (of n) w) = Q e h (of n) (D e h w) := by
  apply foot_eq w ((D e h).comp (S e (of n)).toMonoidHom)
    ((Q e h (of n)).toMonoidHom.comp (D e h))
  intro x _
  change D e h (S e (of n) (of x)) = Q e h (of n) (D e h (of x))
  obtain ⟨⟨i,k⟩ | b, rfl⟩ := e.surjective x
  · rw [S_step, D_cell, D_cell, map_mul, MulAut.mul_apply]
  · rw [S_rest, D_rest, Q_of, MulAut.mul_apply, S_rest, (hr n).spare]

end Bergman
