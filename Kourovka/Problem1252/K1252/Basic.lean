import Mathlib

set_option autoImplicit false
namespace K1252
inductive Term (ι : Type) where
  | var : ι → Term ι
  | one : Term ι
  | mul : Term ι → Term ι → Term ι
  | inv : Term ι → Term ι
  | sup : Term ι → Term ι → Term ι
  | inf : Term ι → Term ι → Term ι

variable {ι κ : Type}

def Term.eval {G : Type*} [Group G] [Lattice G] (x : ι → G) : Term ι → G
  | .var i => x i
  | .one => 1
  | .mul a b => a.eval x * b.eval x
  | .inv a => (a.eval x)⁻¹
  | .sup a b => a.eval x ⊔ b.eval x
  | .inf a b => a.eval x ⊓ b.eval x

abbrev run {G : Type*} [Group G] [Lattice G] (T : κ → Term ι) (x : ι → G) : κ → G :=
  fun i => (T i).eval x

def Split (T : κ → Term ι) (S : ι → Term κ) : Prop :=
  ∀ {G : Type} [Group G] [Lattice G] [MulLeftMono G] [MulRightMono G]
    (x : ι → G), run S (run T x) = x

def DirectFinite (ι : Type) : Prop :=
  ∀ T S : ι → Term ι, Split T S → Split S T

end K1252
