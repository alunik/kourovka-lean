import K196.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Int.Interval

/-!
# The lower near Frattini subgroup of the infinite dihedral group
-/

namespace K196
open DihedralGroup Subgroup

namespace DihBase

private def entry (b : Bool) (k : ℤ) : DihedralGroup 0 :=
  cond b (r (n := 0) k) (sr (n := 0) k)

private lemma entry_add (b : Bool) (k l : ℤ) :
    entry b k * r (n := 0) l = entry b (k + l) := by
  cases b <;> rfl

/-- Reduce the integer coordinate modulo the nonzero step, separately for
the rotations and the reflections. -/
lemma rotation_index {i : ℤ} (hi : i ≠ 0) :
    (zpowers (r i : DihedralGroup 0)).FiniteIndex := by
  let H := zpowers (r i : DihedralGroup 0)
  let T := Set.Ico (0 : ℤ) |i|
  have : Finite T := (Set.finite_Ico (0 : ℤ) |i|).to_subtype
  let f : Bool × T → DihedralGroup 0 ⧸ H := fun p => ↑(entry p.1 p.2.1)
  apply finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_surjective f
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨b, k, rfl⟩ : ∃ b k, entry b k = g := by
    cases g with
    | r x => exact ⟨true, x, rfl⟩
    | sr x => exact ⟨false, x, rfl⟩
  refine ⟨(b, ⟨k % i, Int.emod_nonneg k hi, Int.emod_lt_abs k hi⟩), ?_⟩
  change (↑(entry b (k % i)) : DihedralGroup 0 ⧸ H) = ↑(entry b k)
  apply QuotientGroup.eq.mpr
  refine mem_zpowers_iff.mpr ⟨k / i, ?_⟩
  have hp (p q : ℤ) : (r (n := 0) p) ^ q = r (n := 0) (p * q) :=
    r_zpow (n := 0) p q
  rw [eq_inv_mul_iff_mul_eq, hp, entry_add, Int.emod_add_mul_ediv]

lemma rotation_zero {i : ZMod 0} (h : r i ∈ lower (DihedralGroup 0)) : i = 0 := by
  by_contra hi
  have hb := mem_lower.mp h ⊥ (by rw [bot_sup_eq]; exact rotation_index (i := i) hi)
  exact (inferInstance : Infinite (DihedralGroup 0)).not_finite (finiteIndex_bot_iff.mp hb)

end DihBase

/-- A reflection in the normal subgroup would give a nonzero rotation
by multiplication with a conjugate. -/
theorem dih_lower : lower (DihedralGroup 0) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  rintro (i | i) hi
  · rw [DihBase.rotation_zero hi, r_zero]
  · have hc := (inferInstance : (lower (DihedralGroup 0)).Normal).conj_mem _ hi (r (-1))
    rw [r_mul_sr, sub_neg_eq_add, inv_r, neg_neg, sr_mul_r] at hc
    have hr := (lower (DihedralGroup 0)).mul_mem hi hc
    rw [sr_mul_sr, add_assoc, add_sub_cancel_left, one_add_one_eq_two] at hr
    exact (two_ne_zero (DihBase.rotation_zero hr)).elim

end K196
