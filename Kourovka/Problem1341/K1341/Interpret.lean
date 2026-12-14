import K1341.Predicates

namespace K1341
variable {G : Type} [Group G]

def Domain (a b c x : G) : Prop :=
  x * a = a * x ∧ Mark (b * x * c * x⁻¹)

def Rel (b c x y z : G) : Prop :=
  let u := x * y ^ 2 * z ^ 4
  Mark (b * u * c * u⁻¹)

def value (a : G) (n : ℕ) : G := a ^ ((8 : ℕ) ^ n)

end K1341
