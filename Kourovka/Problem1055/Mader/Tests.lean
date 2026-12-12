import Mader.Basic
set_option autoImplicit false
universe u
namespace Mader
variable {A : Type u} [AddCommGroup A]

def OnSocle (p : ℕ) (f : Op A) : Prop := ∀ a, p • a = 0 → f a = 0
def OnTop (p : ℕ) (f : Op A) : Prop := ∀ a, ∃ b, f a = p • b
def Bottom (p : ℕ) (a : A) : Prop :=
  p • a = 0 ∧ ∀ f : Op A, OnTop p f → f a = 0

/-- The matrix entries are represented by endomorphisms. P describes
the space tested for injectivity, and Z specifies the zero coefficients. -/
def MatrixTest (P : A → Prop) (Z : Op A → Prop) : Prop :=
  ∃ (I J : Type u) (d : I) (T : J → List (I × Op A)) (s : ℕ → I → Op A),
    (∀ y : I → A, (∀ i, P (y i)) → (∀ j, row (T j) y = 0) → ∀ i, y i = 0) ∧
    (∀ n, Z (s n d - AddMonoidHom.id A)) ∧
    (∀ j, ∃ N : ℕ, ∀ n ≥ N, Z (opRow (T j) (s n)))

def SocleTest (p : ℕ) (A : Type u) [AddCommGroup A] : Prop :=
  MatrixTest (fun a : A => p • a = 0) (OnSocle p)
def TopTest (p : ℕ) (A : Type u) [AddCommGroup A] : Prop :=
  MatrixTest (Bottom p (A := A)) (OnTop p)

def oneSeq (A : Type u) [AddCommGroup A] : Seq A := fun _ => AddMonoidHom.id A
def Small (x : Seq A) : Prop := ∃ N, ∀ n ≥ N, x n = 0

def Trace (P : A → Prop) (Z : Op A → Prop) : Prop :=
  ∃ h : Map A, Equivariant h ∧ (∀ x, P (h x)) ∧
    h (oneSeq A) ≠ 0 ∧ (∀ x, Small x → h x = 0) ∧
    ∀ x, (∀ i, Z (x i)) → h x = 0

end Mader
