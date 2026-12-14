import K739.Arithmetic

noncomputable section
open Matrix Equiv
namespace K739

private def actInt {X : Type} (g : Perm X) (y : X × X → ℤ) : X × X → ℤ :=
  fun v => y (push g⁻¹ v)

/-- Evaluate the four blocks on an integral coordinate vector. -/
private def intColumn {X : Type} [DecidableEq X] (o : X) (a b : Perm X)
    (s t : ℕ) (j : X × X) : Ix X → ℤ :=
  let y := Pi.single j (1 : ℤ)
  let r := a * b
  let w := a ^ s * b * a ^ t * b
  let z := actInt (a ^ s) y + actInt (a ^ s * b * a ^ t) y
  Sum.elim (y + actInt b y)
    (Sum.elim (actInt a y + actInt r (actInt a y) + actInt (r ^ 2) (actInt a y))
      (Sum.elim (z + actInt w z) (fun u => y (o, u))))

private theorem intColumn_cast {X : Type} [DecidableEq X] (o : X) (a b : Perm X)
    (s t : ℕ) (i : Ix X) (j : X × X) :
    equations o a b s t (Pi.single j 1) i = (intColumn o a b s t j i : ℚ) := by
  rcases i with i | i | i | i <;>
    simp [equations, intColumn, actInt, act, Pi.single_apply]

theorem delta_integral (p : ℕ) [Fact p.Prime] (s t : ℕ) :
    ∃ d : ℤ, delta p s t = (d : ℚ) := by
  let M : Matrix (Ix (Pt p)) (Pt p × Pt p) ℤ :=
    Matrix.of fun i j => intColumn none (A p) (B p) s t j i
  have h (i j) : residueMatrix p s t i j = (M i j : ℚ) :=
    intColumn_cast none (A p) (B p) s t i j
  refine ⟨(Mᵀ * M).det, ?_⟩
  rw [delta, Int.cast_det]
  apply congrArg Matrix.det
  ext i j
  simp [Matrix.mul_apply, h]

end K739
