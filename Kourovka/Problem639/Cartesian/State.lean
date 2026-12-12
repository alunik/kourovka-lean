import Cartesian.Basic

set_option autoImplicit false
universe u
namespace Cartesian

structure State (S : Type u) [Group S] where
  A : Family.{u}
  ready : Ready A
  H : Subgroup A.total
  d : ℕ
  depth : Depth H d
  f : H →* (ℕ → S)
  p : H →* S
  ev : ∀ x, EC (f x) (p x)
  m : ℕ
  full : Full f m

structure Link {S : Type u} [Group S] (X Y : State S) where
  Q : Y.A.total → X.A.total
  lower : ∀ i : X.A.ι, ∀ y z : Y.A.total,
    (∀ j, Y.A.rank j < X.A.rank i → y j = z j) → Q y i = Q z i
  mem : ∀ y : Y.H, Q y ∈ X.H
  compat : ∀ y : Y.H, X.f ⟨Q y, mem y⟩ = Y.f y
  lt : X.m < Y.m

end Cartesian
