import K1254.Pair
import K1254.Pure
import K1254.Fix

/-! Preserving the comparison with a period by simultaneous conjugation. -/

namespace K1254

private theorem conj_R (x : ℝ) (H : ℝ → ℝ) :
    -(⟨0, H⟩ : W) + R x + ⟨0, H⟩ = tilt x H := by
  apply W.ext
  · simp [tilt]
  · funext t
    simp [tilt, sub_eq_add_neg, add_comm]

/-- A term on the two pure inputs which fixes the origin is the identity.
It thus remains the identity after conjugation, even if the conjugator moves the origin. -/
theorem conj_fix (s : T Idx) (i k : Idx) (r z : ℝ) (H : ℝ → ℝ)
    (h : ∀ t, H (t + z) = H t)
    (hs : Fix (s.eval (pair i k (R r) (R z)))) :
    Fix (s.eval (pair i k (tilt r H) (R z))) := by
  have hpure : ∀ j t, (pair i k (R r) (R z) j).f t = 0 := by
    intro j t
    unfold pair
    split
    · rfl
    · split <;> rfl
  have he : s.eval (pair i k (R r) (R z)) = 0 :=
    W.ext hs.1 (funext (s.pure _ hpure))
  have hz : tilt z H = R z := by
    apply W.ext
    · rfl
    funext t
    simp [tilt, h]
  have ha : pair i k (tilt r H) (R z) =
      fun j => -(⟨0, H⟩ : W) + pair i k (R r) (R z) j + ⟨0, H⟩ := by
    funext j
    unfold pair
    split
    · exact (conj_R r H).symm
    · split
      · exact ((conj_R z H).trans hz).symm
      · simp
  rw [ha, s.conj, he, add_zero, neg_add_cancel]
  exact fix_zero

end K1254
