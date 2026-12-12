import K2014.Upper
import K2014.Exterior

namespace K2014

open Model

/-- Witnesses for all the finite tests used in the coproduct argument. -/
noncomputable def tests : Tests where
  H := Model.H
  hl := U.laws
  h1 := ⟨1, 0, 0⟩
  h2 := ⟨0, 1, 0⟩
  hc := by decide
  D := Model.D
  dl := U.laws
  X := ⟨1, 0, 0⟩
  Y := ⟨0, 1, 0⟩
  Z := ⟨0, 0, 1⟩
  xc := by decide
  yc := by decide
  xy := by decide
  zc := U.central _
  zn := by decide
  dc := d_cube_mul
  B := Model.B
  bl := B.laws
  P := ⟨1, 0, 0, 0, 0, 0, 0⟩
  Q := ⟨0, 1, 0, 0, 0, 0, 0⟩
  R := ⟨0, 0, 0, 1, 0, 0, 0⟩
  bc := B.cube
  bn := by decide

end K2014
