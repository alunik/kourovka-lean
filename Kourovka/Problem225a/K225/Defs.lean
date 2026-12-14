import Mathlib

/-! Two-sided orders and a test involving a single subgroup and its real characters. -/
set_option autoImplicit false
namespace K225

def orders (G : Type*) [Group G] : Set (G → G → Prop) :=
  {r | IsStrictTotalOrder G r ∧
       (∀ a b c, r a b → r (c * a) (c * b)) ∧
       (∀ a b c, r a b → r (a * c) (b * c))}

variable {G : Type*} [Group G]

def test (H : Subgroup G) : Prop :=
  ∀ F : Finset G, 1 ∉ F → ∃ S : Set G,
    1 ∉ S ∧
    (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧
    (∀ g : G, ∀ x ∈ S, MulAut.conj g x ∈ S) ∧
    (∀ x ∈ S, x ∉ H → ∀ h ∈ H, x * h ∈ S) ∧
    (∀ x ∈ F, x ∈ S ∨ x⁻¹ ∈ S)

/-- The conjugate g⁻¹Hg. -/
def translate (H : Subgroup G) (g : G) : Subgroup G :=
  H.comap (MulAut.conj g).toMonoidHom

/-- Outside H the values of f are unused. -/
def eligible (H : Subgroup G) (f : G → ℝ) : Prop :=
  (∀ x ∈ H, ∀ y ∈ H, f (x * y) = f x + f y) ∧
  (∃ x ∈ H, 0 < f x) ∧
  (∀ g : G, translate H g < H → ∀ x ∈ translate H g, f x = 0) ∧
  (∀ g : G, translate H g = H → ∀ x ∈ H, (0 < f (MulAut.conj g x) ↔ 0 < f x))

def saturation (H : Subgroup G) (f : G → ℝ) : Set G :=
  {x | ∃ g : G, x ∈ translate H g ∧ 0 < f (MulAut.conj g x)}

def pieces (G : Type*) [Group G] : Set (Set G) :=
  {D | ∃ (H : Subgroup G) (f : G → ℝ), test H ∧ eligible H f ∧ D = saturation H f}

structure Cone (P : Set G) : Prop where
  one : (1 : G) ∉ P
  mul : ∀ {x y}, x ∈ P → y ∈ P → x * y ∈ P
  conj : ∀ (g : G) {x}, x ∈ P → MulAut.conj g x ∈ P
  total : ∀ {x : G}, x ≠ 1 → x ∈ P ∨ x⁻¹ ∈ P

def Compatible (P : Set G) (H : Subgroup G) : Prop :=
  ∀ x ∈ P, x ∉ H → ∀ h ∈ H, x * h ∈ P

end K225
