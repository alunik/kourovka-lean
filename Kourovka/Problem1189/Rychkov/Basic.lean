import Mathlib.Basic.Finite.Prod
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Module.Pi

set_option autoImplicit false

namespace Rychkov

universe u v
variable {I : Type u} {A : Type v} [AddCommGroup A]

/-- Integer functions with finite range. -/
def bounded (I : Type u) : AddSubgroup (I → ℤ) where
  carrier := {f | (Set.range f).Finite}
  zero_mem' := by
    exact (Set.finite_singleton (0 : ℤ)).subset (by rintro _ ⟨i, rfl⟩; rfl)
  add_mem' := by
    intro f g hf hg
    exact Set.Finite.subset ((Set.Finite.prod (s := Set.range f) (t := Set.range g)
      hf hg).image (fun p => p.1 + p.2)) (by
        rintro _ ⟨i, rfl⟩
        exact ⟨(f i, g i), ⟨⟨i, rfl⟩, ⟨i, rfl⟩⟩, rfl⟩)
  neg_mem' := by
    intro f hf
    exact Set.Finite.subset (Set.Finite.image Neg.neg (show (Set.range f).Finite from hf))
      (by rintro _ ⟨i, rfl⟩; exact ⟨f i, ⟨i, rfl⟩, rfl⟩)

/-- Each point occurs in only finitely many supports. -/
def Admissible (w : ℕ → bounded I) : Prop :=
  ∀ i : I, ∃ N : ℕ, ∀ n ≥ N, (w n : I → ℤ) i = 0

def Recurs (u y : ℕ → A) : Prop :=
  ∀ n : ℕ, y n = u n + (n + 2) • y (n + 1)

def Test (m : bounded I →+ A) : Prop :=
  (∀ w : ℕ → bounded I, Admissible w → ∃ y : ℕ → A, Recurs (m ∘ w) y) ∧
  (∀ a : A, ∃ w : ℕ → bounded I, Admissible w ∧
    ∃ y : ℕ → A, Recurs (m ∘ w) y ∧ y 0 = a)

def RootClosed (A : Type v) [AddCommGroup A] : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ a : A, ∃ b : A, n • b = a

end Rychkov
