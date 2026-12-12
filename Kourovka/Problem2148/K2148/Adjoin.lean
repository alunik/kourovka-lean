import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Conj

namespace K2148
variable {E : Type} [Group E]

def adjoin (N : Subgroup E) (u : E) : Subgroup E :=
  N ⊔ Subgroup.normalClosure ({u} : Set E)

instance (N : Subgroup E) [N.Normal] (u : E) : (adjoin N u).Normal := by
  unfold adjoin
  infer_instance

theorem le_adjoin (N : Subgroup E) (u : E) : N ≤ adjoin N u := le_sup_left

theorem mem_adjoin (N : Subgroup E) (u : E) : u ∈ adjoin N u :=
  (show Subgroup.normalClosure ({u} : Set E) ≤ adjoin N u from le_sup_right)
    (Subgroup.subset_normalClosure (Set.mem_singleton u))

/-- If a power is made central, the commutator with a noncommuting word dies. -/
theorem killed_word {z : E} (hz : ∀ x, Commute x z)
    (N : Subgroup E) [N.Normal] (f : FreeGroup Bool →* E)
    {w v : FreeGroup Bool} (hne : w*v ≠ v*w) {n : ℕ} (hn : 0 < n) (j : ℤ) :
    ∃ t : FreeGroup Bool, t ≠ 1 ∧ f t ∈ adjoin N ((f w)^n*z^j) := by
  let M := adjoin N ((f w)^n*z^j)
  let π := QuotientGroup.mk' M
  have h := mem_adjoin N ((f w)^n*z^j)
  have h1 : π ((f w)^n*z^j) = 1 := (QuotientGroup.eq_one_iff _).mpr h
  have h2 : π ((f w)^n) = (π (z^j))⁻¹ := by
    rw [map_mul] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hcz : Commute (π (f v)) (π (z^j)) := by
    unfold Commute SemiconjBy
    rw [← map_mul, ← map_mul, (hz (f v)).zpow_right j]
  have hc := hcz.symm.inv_left
  refine ⟨(w^n*v)⁻¹ * (v*w^n), ?_, ?_⟩
  · rw [Ne, inv_mul_eq_one]
    intro hv
    have hcom : (v⁻¹*w*v)^n = w^n := by
      calc
        _ = (v⁻¹*w*(v⁻¹)⁻¹)^n := by rw [inv_inv]
        _ = v⁻¹*w^n*v := by rw [conj_pow, inv_inv]
        _ = w^n := by rw [mul_assoc, hv, inv_mul_cancel_left]
    have H : v⁻¹*w*v = w := pow_left_injective hn.ne' hcom
    apply hne
    calc
      _ = v * (v⁻¹*w*v) := by group
      _ = _ := by rw [H]
  · change f _ ∈ M
    apply (QuotientGroup.eq_one_iff _).mp
    change π (f _) = 1
    rw [map_mul, map_inv, map_mul, map_mul, map_pow, map_mul, map_inv, map_mul,
      map_mul, map_pow f, h2, hc.eq, inv_mul_cancel]

end K2148
