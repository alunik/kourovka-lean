import K1411.Path
import K1411.Matrices

noncomputable section
namespace K1411
open Matrix Polynomial

lemma upper_zero (r : R) : score (up r) = 0 := by
  have hb : emb (up r) ∈ borel := by
    change Polynomial.map (algebraMap D K) (up r 1 0) = 0
    simp [up]
  have h := Normal.appendB flag_right (Normal.base consts.one_mem) hb
  have hf : flag (emb (up r)) = flag 1 := by simpa using flag_left (up r) 1
  apply score_eq
  simpa only [one_mul, hf, sub_self, add_zero] using h

lemma score_one : score 1 = 0 := by
  apply score_eq
  rw [map_one]
  exact .base consts.one_mem

lemma score_inv (a : G) : score a⁻¹ = -score a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← score_mul, inv_mul_cancel, score_one]

lemma lower_zero (r : R) : score (lo r) = 0 := by
  rw [lower_as_upper, score_mul, score_mul, score_inv, upper_zero, add_zero, add_neg_cancel]

theorem elementary_zero : ∀ g ∈ elementary R, score g = 0 := by
  let H : Subgroup G :=
    { carrier := {g | score g = 0}
      one_mem' := score_one
      mul_mem' := by
        intro a b ha hb
        change score a = 0 at ha
        change score b = 0 at hb
        change score (a*b) = 0
        rw [score_mul, ha, hb, add_zero]
      inv_mem' := by
        intro a ha
        change score a = 0 at ha
        change score (a⁻¹) = 0
        rw [score_inv, ha, neg_zero] }
  have he : elementary R ≤ H := by
    apply (Subgroup.closure_le H).mpr
    rintro _ (⟨a,rfl⟩ | ⟨a,rfl⟩)
    · exact upper_zero _
    · exact lower_zero _
  exact fun _ hg => he hg

lemma up_cancel (r : Polynomial K) : up r * up (-r) = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [mul_entry]
  fin_cases i <;> fin_cases j <;> simp [up]

/-- The three-step path has sum one on its marked coordinate. -/
theorem basis_lift (n : ℕ) : ∃ a ∈ spec.ker, score a = Finsupp.single n 1 := by
  obtain ⟨m,b,hb,hm,r,hr⟩ := get_matrix n
  refine ⟨m * lo r, hr, ?_⟩
  rw [score_mul, lower_zero, add_zero]
  have h₁ := Normal.appendB flag_right (Normal.base consts.one_mem) (up_borel (mark n))
  rw [one_mul, zero_add, flag_mark] at h₁
  have h₂ := Normal.appendB flag_right (h₁.appendC hb) (up_borel (tilt n))
  have hmid : up (mark n) * b = emb m * up (-tilt n) := by
    rw [hm, mul_assoc (up _ * b), up_cancel, mul_one]
  have hflag : flag (emb m) = flag 1 := by simpa using flag_left m 1
  rw [← hm, hflag, hmid, flag_left, flag_tilt, sub_zero, sub_add_cancel] at h₂
  exact score_eq h₂

end K1411
