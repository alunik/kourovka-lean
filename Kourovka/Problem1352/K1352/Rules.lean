import K1352.MatchDef
import K1352.Sub
namespace K1352.Forest
variable {I X Y : Type} {T : I → Theory} {F : Forest T X} {j : I} {β : X → X}

def Fixed (F : Forest T X) (j : I) (b : Y) (f : X → Y) : Prop :=
  ∀ x : X, F.ground x → F.root x ≠ some j → f x = b

def Matching.Rules (m : F.Matching β j) (b : Y) (f : X → Y) (z : X) : Prop :=
  ∀ (i : I), i ≠ j → ∀ u : F.Unary, F.root u.val = some i →
    (F.root (β u.val) = some i → f (F.real u z) = b) ∧
    (F.root (β u.val) ≠ some i → f (F.real u z) = f (F.real (m.partner i u) z))

end K1352.Forest
