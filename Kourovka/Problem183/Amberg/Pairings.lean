import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Prod
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Ring

/-! The determinant pairing on the tensor product and its crossed version. -/

noncomputable section

namespace Amberg

abbrev F := ZMod 5
abbrev U := ℕ →₀ F
abbrev V := U × U
abbrev T := TensorProduct F U V

def z : U →ₗ[F] V →ₗ[F] T := TensorProduct.mk F U V

private def dot : U →ₗ[F] U →ₗ[F] F :=
  Finsupp.lift (U →ₗ[F] F) F ℕ (fun i => Finsupp.lapply i)

private theorem dot_single (i : ℕ) (u : U) : dot (Finsupp.single i 1) u = u i := by
  rw [dot, Finsupp.lift_apply, Finsupp.sum_single_index, one_smul]
  · rfl
  · exact zero_smul _ _

def L : T →ₗ[F] F × F :=
  TensorProduct.lift (LinearMap.mk₂ F (fun (u : U) (v : V) => (dot u v.1, dot u v.2))
    (by intros; ext <;> simp)
    (by intros; ext <;> simp)
    (by intros; ext <;> simp)
    (by intros; ext <;> simp))

private theorem L_z (u : U) (v : V) : L (z u v) = (dot u v.1, dot u v.2) := rfl

def P : T →ₗ[F] T →ₗ[F] F :=
  LinearMap.mk₂ F (fun (a b : T) => (L a).1 * (L b).2 - (L a).2 * (L b).1)
    (by intros; simp; ring)
    (by intros; simp [smul_eq_mul]; ring)
    (by intros; simp; ring)
    (by intros; simp [smul_eq_mul]; ring)

theorem P_apply (a b : T) : P a b = (L a).1 * (L b).2 - (L a).2 * (L b).1 := rfl

private theorem extT {M : Type} [AddCommMonoid M] [Module F M] {g h : T →ₗ[F] M}
    (e : ∀ u v, g (z u v) = h (z u v)) : g = h :=
  TensorProduct.ext' e

/-- Fix the first simple tensor and extend the pairing in the other tensor. -/
private def crossed (u : U) (v : V) : T →ₗ[F] F :=
  TensorProduct.lift (P.compl₁₂ (z u) (z.flip v)).flip

private theorem crossed_z (u x : U) (v y : V) :
    crossed u v (z x y) = P (z u y) (z x v) := rfl

def D : T →ₗ[F] T →ₗ[F] F :=
  TensorProduct.lift (LinearMap.mk₂ F crossed
    (by intros; apply extT; intros; simp [crossed_z])
    (by intros; apply extT; intros; simp [crossed_z])
    (by intros; apply extT; intros; simp [crossed_z])
    (by intros; apply extT; intros; simp [crossed_z]))

theorem D_z (u x : U) (v y : V) :
    D (z u v) (z x y) = P (z u y) (z x v) := rfl

theorem D_skew (a b : T) : D a b = - D b a := by
  have skew : D = -D.flip := by
    apply extT
    intro u v
    apply extT
    intro x y
    change D (z u v) (z x y) = -D (z x y) (z u v)
    rw [D_z, D_z, P_apply, P_apply]
    ring
  exact LinearMap.congr_fun (LinearMap.congr_fun skew a) b

theorem basis_pair (i j : ℕ) (h : i ≠ j) :
    let u := (Finsupp.single i (1 : F) - Finsupp.single j (1 : F) : U)
    2 * D (z u (0,u)) (z u (u,0)) ≠ 0 := by
  intro u
  have hu : dot u u = 2 := by
    dsimp only [u]
    rw [map_sub dot, LinearMap.sub_apply, dot_single, dot_single]
    simp only [Finsupp.sub_apply, Finsupp.single_apply, h, h.symm, ite_true, ite_false]
    decide
  rw [D_z, P_apply, L_z, L_z]
  simp only [hu, map_zero]
  decide

end Amberg
