import Mathlib

noncomputable section
namespace K1616

abbrev Word := FreeMonoid Bool
abbrev Poly := MonoidAlgebra ℚ Word
def mon (w : Word) : Poly := MonoidAlgebra.single w 1

def foldW : ℕ → Bool → Word
  | 0, _ => 1
  | n+1, c => foldW n false * FreeMonoid.of c * foldW n true

def pair (p q : Poly) : ℚ := p.coeff.sum (fun w a => a * q.coeff w)

def Homog (n : ℕ) (p : Poly) : Prop :=
  ∀ w : Word, p.coeff w ≠ 0 → w.toList.length = n

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) (Polynomial ℚ)
def PI (d : ℕ) (p : Poly) : Prop :=
  ∀ a : Bool → Mat d,
    p.coeff.sum (fun w q => q • FreeMonoid.lift a w) = 0

def iter {G : Type} [Group G] (g h : G) : ℕ → G
  | 0 => g
  | n+1 => (iter g h n)⁻¹ * h⁻¹ * iter g h n * h

def LeftEngel {G : Type} [Group G] (h : G) : Prop :=
  ∀ g : G, ∃ n : ℕ, iter g h n = 1

def Answer : Prop :=
  ∃ (G : Type) (grp : Group G) (ord : LinearOrder G),
    (∀ a b c : G, a < b → c*a < c*b ∧ a*c < b*c) ∧
    ∃ r s : G, LeftEngel r ∧ LeftEngel s ∧ ¬ LeftEngel (r * s)

end K1616
