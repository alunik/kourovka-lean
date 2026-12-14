import Mathlib

/-! Coordinates for the example. The invariant subspace has last coordinate zero. -/
namespace K1745

abbrev F := ZMod 23
abbrev V := Fin 6 → F
abbrev G := V ≃ₗ[F] V

def rot (k : Fin 5) (i : Fin 6) : Fin 6 :=
  if i = 5 then 5 else ⟨(i.val + k.val) % 5, by omega⟩

def Weights (d : V) : Prop := ∀ i, d i ^ 11 = 1

def Acts (y : G) (k : Fin 5) (d : V) : Prop :=
  ∀ (v : V) (i : Fin 6), y v i = d i * v (rot k i)

def Monomial (y : G) : Prop := ∃ k d, Weights d ∧ Acts y k d

def Diagonal (y : G) : Prop := ∃ d, Weights d ∧ Acts y 0 d

def Pres (y : G) : Prop := ∀ v : V, (y v 5 = 0 ↔ v 5 = 0)

def Good (y : G) : Prop :=
  y ^ 11 = 1 ∨ ∃ c : F, ∀ v : V, v 5 = 0 → (y ^ 5 : G) v = c • v

end K1745
