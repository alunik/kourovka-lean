import Mathlib

/-! Rational subsets and the property in Kourovka 18.85. -/

open scoped Pointwise

namespace Roman

variable {G : Type*} [Group G]

inductive RatSet : Set G → Prop
  | finite {s : Set G} (h : s.Finite) : RatSet s
  | union {s t : Set G} (hs : RatSet s) (ht : RatSet t) : RatSet (s ∪ t)
  | mul {s t : Set G} (hs : RatSet s) (ht : RatSet t) : RatSet (s * t)
  | star {s : Set G} (hs : RatSet s) : RatSet (Submonoid.closure s : Set G)

def IC (G : Type*) [Group G] : Prop :=
  ∀ ⦃s t : Set G⦄, RatSet s → RatSet t → RatSet (s ∩ t)

def BooleanRat (G : Type*) [Group G] : Prop :=
  IC G ∧ ∀ ⦃s : Set G⦄, RatSet s → RatSet sᶜ

def VA (G : Type*) [Group G] : Prop :=
  ∃ A : Subgroup G, A.FiniteIndex ∧ IsMulCommutative A

def Noeth (H : Subgroup G) : Prop :=
  ∀ S : Subgroup G, S ≤ H → S.FG

def OrbitLaw (G : Type*) [Group G] : Prop :=
  ∀ a t : G, (∀ i j : ℤ, Commute (t ^ i * a * (t ^ i)⁻¹) (t ^ j * a * (t ^ j)⁻¹)) →
    ∃ n : ℕ, 0 < n ∧ Commute (t ^ n) a

end Roman
