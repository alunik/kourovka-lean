import K1616.Defs
noncomputable section
namespace K1616

def killed (P : ℕ → Poly) (f : Poly) : Prop :=
  ∀ (e : ℕ) (u v : Word), pair (P e) (mon u * f * mon v) = 0

def Witnesses (P : ℕ → Poly) : Prop :=
  P 0 = 1 ∧
  (∀ e, ∃ L, Homog L (P e)) ∧
  (∀ n, ∃ e u v, (P e).coeff (u * (FreeMonoid.of false * foldW n true) * v) = 1) ∧
  ∀ f : Poly, f.coeff 1 = 0 → ∃ j : ℕ, killed P (f ^ j)

def RingExample : Prop :=
  ∃ (S : Type) (_r : Ring S) (_a : Algebra ℚ S) (σ : S →+* Polynomial S),
    Function.Injective σ ∧ (∀ a, (σ a).coeff 0 = 0 → IsNilpotent a) ∧
    ∃ x y : S, σ x = Polynomial.monomial 1 x ∧ σ y = Polynomial.monomial 1 y ∧
      ∀ n, x * FreeMonoid.lift (fun c : Bool => if c then y else x) (foldW n true) ≠ 0

def subst (p : Poly) : Poly →ₐ[ℚ] Poly :=
  MonoidAlgebra.lift ℚ Poly Word (FreeMonoid.lift (fun c => p * mon (FreeMonoid.of c)))

def expand (p H : Poly) : Poly := subst p H * p

def lit (n : ℕ) (p : Poly) : Prop :=
  Homog (2^n-1) p ∧ ∀ c, p.coeff (foldW n c) = 1
end K1616
