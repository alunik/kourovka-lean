import Mathlib

/-! Parameters for Antonov and Sesekin's Kourovka 6.2.
The abelian coordinate is written multiplicatively. -/
set_option autoImplicit false
namespace K62
universe u

def Closed {G : Type u} [Group G] (B : Subgroup G) : Prop :=
  Subgroup.centralizer (Subgroup.centralizer (B : Set G) : Set G) = B

def Sublattice (G : Type u) [Group G] : Prop :=
  ∀ B C : Subgroup G, Closed B → Closed C →
    Closed (B ⊓ C) ∧
    Subgroup.centralizer ((Subgroup.centralizer (B : Set G) ⊓
      Subgroup.centralizer (C : Set G) : Subgroup G) : Set G) = B ⊔ C

def Rows {Q : Type u} (N : Q → Set Q) (S : Set Q) : Set Q :=
  {z | ∃ t ∈ S, z ∈ N t}

def Test {Q : Type u} [Group Q] (N : Q → Set Q) : Prop :=
  ∀ (H : Subgroup Q) (x : Q), x ∉ H →
    ∃ p : Ultrafilter Q, N x ∈ p ∧
      ∀ S : Set Q, Rows N S ∈ p → ∃ y ∉ H, N y ⊆ Rows N S

def Vertex {Q : Type u} [Group Q] (N : Q → Set Q) : Prop :=
  ∀ (H : Subgroup Q) (x : Q), x ∉ H →
    ∃ z ∈ N x, ∀ t ∈ N z, ∃ y ∉ H, N y ⊆ N t

def Table {Q A : Type u} [Group Q] [CommGroup A] (f : Q → Q → A) : Prop :=
  (∀ x, f 1 x = 1) ∧ (∀ x, f x 1 = 1) ∧
  ∀ x y z, f x y * f (x*y) z = f y z * f x (y*z)

def Fits {Q A : Type u} [Group Q] [CommGroup A] (N : Q → Set Q) (f : Q → Q → A) : Prop :=
  Table f ∧ (∀ x, N x = ∅ ↔ x = 1) ∧
  ∀ x y, y ∈ N x ↔ ¬ (x*y = y*x ∧ f x y = f y x)

def Model (G : Type u) [Group G] {Q A : Type u} [Group Q] [CommGroup A]
    (f : Q → Q → A) : Prop :=
  ∃ e : G ≃ A × Q, ∀ g h : G,
    e (g*h) = ((e g).1 * (e h).1 * f (e g).2 (e h).2, (e g).2 * (e h).2)

def Equivalent {Q A R B : Type u} [Group Q] [CommGroup A] [Group R] [CommGroup B]
    (f : Q → Q → A) (k : R → R → B) : Prop :=
  ∃ (a : A ≃* B) (v : Q ≃* R) (b : Q → B), ∀ x y,
    a (f x y) * b (x*y) = b x * b y * k (v x) (v y)

def Classified (G : Type u) [Group G] : Prop :=
  ∃ (Q A : Type u) (_ : Group Q) (_ : CommGroup A) (N : Q → Set Q) (f : Q → Q → A),
    Fits N f ∧ Test N ∧ Model G f

end K62
