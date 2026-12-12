import Artamonov.Statement
import Mathlib.GroupTheory.PresentedGroup

/-! A presentation imposing both identities on arbitrary words. -/
set_option autoImplicit false

namespace Artamonov

abbrev Index := Set ℕ
abbrev Letter := Option Index

def comm {G : Type*} [Group G] (x y : G) : G := x * y * x⁻¹ * y⁻¹

theorem map_comm {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) :
    f (comm x y) = comm (f x) (f y) := by
  simp only [comm, map_mul, map_inv]

def rels : Set (FreeGroup Letter) := {r |
  (∃ x, r = x ^ 6) ∨
  ∃ x y z w, r = (comm x y * comm z w) * (comm z w * comm x y)⁻¹}

abbrev F := PresentedGroup rels

def gen (x : Letter) : F := PresentedGroup.of x

theorem free_laws : M F := by
  constructor
  · intro g
    obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective rels g
    rw [← map_pow]
    exact PresentedGroup.one_of_mem (Or.inl ⟨x, rfl⟩)
  · intro a b c d
    obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective rels a
    obtain ⟨y, rfl⟩ := PresentedGroup.mk_surjective rels b
    obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective rels c
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective rels d
    have h : PresentedGroup.mk rels (comm x y * comm z w) =
        PresentedGroup.mk rels (comm z w * comm x y) :=
      PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inr ⟨x, y, z, w, rfl⟩)
    simp only [map_mul, map_comm] at h
    exact h

theorem extend {G : Type*} [Group G] (h : M G) (v : Letter → G) :
    ∃ f : F →* G, ∀ i, f (gen i) = v i := by
  have kills : ∀ r ∈ rels, FreeGroup.lift v r = 1 := by
    rintro r (⟨x, rfl⟩ | ⟨x, y, z, w, rfl⟩)
    · rw [map_pow, h.1]
    · simp only [map_mul, map_inv, map_comm]
      apply mul_inv_eq_one.mpr
      exact h.2 _ _ _ _
  exact ⟨PresentedGroup.toGroup kills, fun _ => PresentedGroup.toGroup.of kills⟩

end Artamonov
