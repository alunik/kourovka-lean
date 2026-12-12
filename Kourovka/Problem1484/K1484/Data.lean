import Mathlib

namespace K1484

variable {R : Type} [Ring R] {H : Subgroup Rˣ}

abbrev valR (a : H) : R := a.val.val

structure TorusData (H : Subgroup Rˣ) where
  X : H
  Y : H
  anti : valR X * valR Y = -(valR Y * valR X)
  dich : ∀ a b : H, valR a * valR b = valR b * valR a ∨
    valR a * valR b = -(valR b * valR a)
  central : ∀ (a : H) (r : R), valR a ^ 2 * r = r * valR a ^ 2
  nodiv : ∀ r : R, (1 + valR X) * r ≠ 1 + valR Y
  homogeneous : ∀ f g : R, f * g = 1 - valR X ^ 2 →
    valR X * f = f * valR X ∨ valR X * f = -(f * valR X)

end K1484
