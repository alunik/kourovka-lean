import Roman.Words
import Roman.Basic
import Roman.Marker

/-! Rationality of the two word families and transfer of the separation result
through an arbitrary homomorphism. Only the forward inclusion for intersection
is needed. -/

open scoped Pointwise

namespace Roman

variable {G Q : Type*} [Group G] [Group Q]

theorem rat_test (ic : IC G) (u a b : G) : RatSet (test u a b) := by
  have hZ : RatSet (Set.range fun k : ℤ => u ^ k) := by
    rw [← Subgroup.coe_zpowers]
    apply RatSet.subgroup
    exact (Subgroup.fg_iff _).mpr
      ⟨{u}, (Subgroup.zpowers_eq_closure u).symm, Set.finite_singleton u⟩
  have hP : RatSet (Set.range fun k : ℕ => u ^ (k+1)) := by
    have h := (RatSet.powers u).mul (RatSet.singleton u)
    rw [Set.mul_singleton, ← Set.range_comp'] at h
    simpa only [pow_succ] using h
  have hW : RatSet (walk u a) := by
    have h₁ := (hZ.mul (.singleton a)).mul hZ
    have h₂ := (h₁.mul (.singleton a)).mul hZ
    have h₃ := (h₂.mul (.singleton a⁻¹)).mul hZ
    exact (h₃.mul (.singleton a⁻¹)).mul hZ
  have hL : RatSet (leftWord u b) :=
    ((((RatSet.singleton b).mul hP).mul (.singleton b⁻¹)).mul hP).mul (.singleton b)
  have hJ : RatSet (rightWord u b) := hP.mul (.singleton b)
  exact ic ((hL.mul hW).mul hL.inv) ((hJ.mul hW).mul hJ.inv)

theorem map_test (q : G →* Q) (u a b : G) :
    q '' test u a b ⊆ test (q u) (q a) (q b) := by
  unfold test
  refine (Set.image_inter_subset q _ _).trans ?_
  simp only [leftWord, rightWord, walk, Set.image_mul, Set.image_inv, Set.image_singleton,
    ← Set.range_comp', map_pow, map_zpow, map_inv]
  exact Set.Subset.rfl

theorem test_map_marker (q : G →* Q) (A : Subgroup Q) [A.Normal] [IsMulCommutative A]
    (a t : G) (ha : q a ∈ A)
    (hp : q a ∉ Subgroup.closure {x | ∃ n : ℕ, 0 < n ∧ (q t)^n * q a * ((q t)^n)⁻¹ = x}) :
    ∃ M : ℕ, 0 < M ∧ test (t^(2*M)) a (t^M * a * (t^M)⁻¹) ⊆ ((A.comap q) : Set G) := by
  obtain ⟨M, hM, h⟩ := marker A (q a) (q t) ha hp
  refine ⟨M, hM, ?_⟩
  intro x hx
  have hi := map_test q _ _ _ (Set.mem_image_of_mem q hx)
  simp only [map_mul, map_inv, map_pow] at hi
  exact h hi

end Roman
