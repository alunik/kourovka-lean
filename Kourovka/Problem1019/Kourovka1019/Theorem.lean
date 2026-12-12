import Kourovka1019.Reductions

/-! Kourovka Notebook 10.19, V. M. Levchuk. -/
set_option autoImplicit false
universe u
namespace Levchuk

theorem kourovka_10_19 {R : Type u} [NonUnitalRing R] (h : Radical R) :
    Agreement R ↔ Principal R ∧ Mixed R ∧ LiftTest R :=
  criterion h

end Levchuk
