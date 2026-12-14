import K1254.Pair
import K1254.Germ
import K1254.Pure
import K1254.Fix

namespace K1254

/-- A strictly positive shift to the right of r forces motion for any tilted input
whose fibre agrees with the constant one on a suitable finite set. -/
theorem perturb {i j : Idx} (hij : i ≠ j) (s : T Idx) {r : ℝ}
    (h : ∀ x, r < x → 0 < (s.eval (pair i j (R x) (R 1))).r) :
    ∃ D : Finset ℝ, ∀ H : ℝ → ℝ, (∀ t ∈ D, H (t+r) - H t = 1) →
      ¬ Fix (s.eval (pair i j (tilt r H) (R 1))) := by
  let b := pair i j ⟨r, fun _ => 1⟩ (R 1)
  let w := fun ε : ℝ => pair i j (R (r + ε)) (R 1)
  have hc : ∀ l t, (b l).f t = (b l).f 0 := by
    intro l t
    by_cases hj : l = j
    · subst l
      simp [b, pair, hij.symm]
    by_cases hi : l = i <;> simp [b, pair, hi, hj]
  have hw : ∀ l ε, 0 < ε → (w ε l).r = (b l).r + ε * (b l).f 0 := by
    intro l ε _
    by_cases hi : l = i
    · simp [b, w, pair, hi]
    by_cases hj : l = j
    · subst l
      simp [b, w, pair, hij.symm]
    · simp [b, w, pair, hi, hj]
  have hmove : ¬ Fix (s.eval b) := by
    rintro ⟨hr, hf⟩
    obtain ⟨δ, hδ, hg⟩ := s.germ b w hc hw
    obtain ⟨ε, hε, he⟩ := exists_between hδ
    have hp : 0 < (s.eval (w ε)).r := h _ (lt_add_of_pos_right _ hε)
    rw [hg ε hε he, hr, hf, mul_zero, add_zero] at hp
    exact lt_irrefl _ hp
  obtain ⟨D, hD⟩ := s.finite_dependence b 0
  refine ⟨D, fun H hH hfix => ?_⟩
  have hr : ∀ l, (pair i j (tilt r H) (R 1) l).r = (b l).r := by
    intro l
    by_cases hi : l = i <;> simp [b, pair, hi, tilt]
  have hf : ∀ l, ∀ t ∈ D, (pair i j (tilt r H) (R 1) l).f t = (b l).f t := by
    intro l t ht
    by_cases hi : l = i
    · simp [b, pair, hi, tilt, hH t ht]
    · simp [b, pair, hi]
  obtain ⟨er, ef⟩ := hD _ hr hf
  exact hmove ⟨er.symm.trans hfix.1, ef.symm.trans hfix.2⟩

end K1254
