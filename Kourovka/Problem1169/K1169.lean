import K1169.Iso

set_option autoImplicit false
namespace K1169
universe u v

theorem classification (X : Type u) (Y : Type v) :
    construction X ∧ exhaustion X ∧ invariant X Y :=
  ⟨construct X, exhaust X, compareActions X Y⟩

end K1169
