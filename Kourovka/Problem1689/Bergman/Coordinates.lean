import Bergman.Base

set_option autoImplicit false
noncomputable section

namespace Bergman
open Tolstykh FreeGroup
universe u
variable {X : Type u}

/-- Agreement on earlier rows, the identity column and the reserve suffices. -/
structure Ready (e : Board X ≃ X) (r : X → X → Prop) (h : AutF X) : Prop where
  fixed : ∀ i k, k ≠ 1 → h (of (e (.inl (i,k)))) = of (e (.inl (i,k)))
  spare : ∀ b, h (of (e (.inr b))) = of (e (.inr b))
  prior : ∀ i (a b : FreeGroup X →* FreeGroup X),
    (∀ j k, k = 1 ∨ r j i → a (of (e (.inl (j,k)))) = b (of (e (.inl (j,k))))) →
    (∀ x, a (of (e (.inr x))) = b (of (e (.inr x)))) →
    a (h (of (e (.inl (i,1))))) = b (h (of (e (.inl (i,1)))))

end Bergman
