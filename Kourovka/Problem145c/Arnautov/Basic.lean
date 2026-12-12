import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Data.Finsupp.Single

/-! The countable-dimensional rational affine space and its coordinate blocks. -/
noncomputable section
namespace Arnautov

abbrev V := ℕ →₀ ℚ
abbrev E := V ≃ᵃ[ℚ] V
def e (i : ℕ) : V := Finsupp.single i 1
def f : V →ₗ[ℚ] ℚ := Finsupp.lsum ℚ (fun _ => LinearMap.id)

@[simp] theorem f_e (i : ℕ) : f (e i) = 1 := by
  simp [f, e]

/-- Outside its block, an affine map fixes both the coordinates and the directions. -/
def Off (S : Set ℕ) (g : E) : Prop :=
  (∀ i ∈ S, ∀ x : V, g x i = x i) ∧ (∀ i ∈ S, g.linear (e i) = e i)

def Bdd (g : E) : Prop := ∃ m : ℕ, Off (Set.Ici m) g

end Arnautov
