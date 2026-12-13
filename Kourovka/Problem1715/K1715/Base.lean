import Mathlib

namespace K1715

structure Tests (G : Type) [Group G] where
  H : ℕ → Subgroup G
  mem : ∀ j (g : G), Decidable (g ∈ H j)
  sep : ∀ g : G, (∀ j, g ∈ H j) → g = 1

abbrev Raw (n : ℕ) := List (ℤ × List (Fin n))
abbrev Vec (n : ℕ) := Fin n → Raw n
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℤ
abbrev Aut (n : ℕ) := RingAut (Poly n)

noncomputable def denote {n : ℕ} (a : Raw n) : Poly n :=
  (a.map fun t => MvPolynomial.C t.1 * (t.2.map MvPolynomial.X).prod).sum

noncomputable def subst {n : ℕ} (a : Vec n) : Poly n →+* Poly n :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => denote (a i))

end K1715
