import Mathlib

/-! The permutation action on finite configurations and push-forward along a map. -/
noncomputable section
namespace K2046

abbrev Lamps (T : Type) := Multiplicative (T →₀ ZMod 2)

variable {T S J : Type} [Group J]

def lampAct (ρ : J →* Equiv.Perm T) : J →* MulAut (Lamps T) where
  toFun g := AddEquiv.toMultiplicative (Finsupp.domCongr (ρ g))
  map_one' := by
    apply MulEquiv.ext
    intro m
    apply Multiplicative.toAdd.injective
    change Finsupp.equivMapDomain (ρ 1) m.toAdd = m.toAdd
    rw [map_one]
    exact Finsupp.equivMapDomain_refl _
  map_mul' g h := by
    apply MulEquiv.ext
    intro m
    apply Multiplicative.toAdd.injective
    change Finsupp.equivMapDomain (ρ (g * h)) m.toAdd =
      Finsupp.equivMapDomain (ρ g) (Finsupp.equivMapDomain (ρ h) m.toAdd)
    rw [map_mul]
    exact Finsupp.equivMapDomain_trans (ρ h) (ρ g) _

lemma lampAct_eq (ρ : J →* Equiv.Perm T) (g : J) (m : Lamps T) :
    (lampAct ρ g m).toAdd = Finsupp.mapDomain (ρ g) m.toAdd :=
  Finsupp.equivMapDomain_eq_mapDomain _ _

lemma lampAct_apply (ρ : J →* Equiv.Perm T) (g : J) (m : Lamps T) (v : T) :
    (lampAct ρ g m).toAdd v = m.toAdd ((ρ g).symm v) := rfl

def push (q : T → S) : Lamps T →* Lamps S where
  toFun m := Multiplicative.ofAdd (m.toAdd.mapDomain q)
  map_one' := congrArg Multiplicative.ofAdd Finsupp.mapDomain_zero
  map_mul' m n := congrArg Multiplicative.ofAdd Finsupp.mapDomain_add

lemma push_equivariant {U : Type} [Group U] (q : T → S)
    (ρ : J →* Equiv.Perm T) (τ : U →* Equiv.Perm S) (g : J) (u : U)
    (e : ∀ v, q ((ρ g) v) = τ u (q v)) (m : Lamps T) :
    push q (lampAct ρ g m) = lampAct τ u (push q m) := by
  apply Multiplicative.toAdd.injective
  rw [lampAct_eq]
  change Finsupp.mapDomain q (lampAct ρ g m).toAdd =
    Finsupp.mapDomain (τ u) (Finsupp.mapDomain q m.toAdd)
  rw [lampAct_eq, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  exact congrArg (fun f : T → S => Finsupp.mapDomain f m.toAdd) (funext e)

end K2046
