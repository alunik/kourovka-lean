import Mathlib

namespace K937

/-- A discrete valued field with residue field of order two.
The integer assigned to zero is ignored. -/
structure DV where
  K : Type
  [fld : Field K]
  [ch : CharP K 2]
  v : K → ℤ
  mul : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y
  add : ∀ {x y : K} {i : ℤ}, (x = 0 ∨ i ≤ v x) → (y = 0 ∨ i ≤ v y) →
    x + y = 0 ∨ i ≤ v (x + y)
  res : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → v x = v y → x + y = 0 ∨ v x < v (x + y)
  unif : ∃ t : K, t ≠ 0 ∧ v t = 1

attribute [instance] DV.fld DV.ch

def DV.Ge (F : DV) (x : F.K) (i : ℤ) : Prop := x = 0 ∨ i ≤ F.v x

structure Act (F : DV) (H : Type) [Group H] where
  ρ : H →* (F.K ≃+* F.K)
  iso : ∀ (g : H) (x : F.K), F.v (ρ g x) = F.v x
  inj : Function.Injective ρ

end K937
