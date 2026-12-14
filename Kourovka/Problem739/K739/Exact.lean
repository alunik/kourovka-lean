import K739.Theorem
import K739.Integral
import K739.Small

namespace K739

/-- An integer determinant for (b) and the complete list of primes in (a). -/
theorem exact_result :
  ∀ (p : ℕ) [Fact p.Prime],
    (∀ (s : ZMod p) (hs : s ≠ 0),
      ∃ d : ℤ, delta p s.val (2 / s).val = (d : ℚ) ∧
        (Finite (Abelianization (quotientMap s hs).ker) ↔ d ≠ 0)) ∧
    ((∀ (s : ZMod p) (hs : s ≠ 0), Finite (Abelianization (quotientMap s hs).ker)) ↔
      p = 2 ∨ p = 3 ∨ p = 5) := by
  intro p hp
  have H := mennicke_both p
  constructor
  · intro s hs
    obtain ⟨d,hd⟩ := delta_integral p s.val (2 / s).val
    refine ⟨d, hd, ?_⟩
    rw [H.1 s hs, hd]
    exact_mod_cast Iff.rfl
  · constructor
    · intro h
      have hlt : p < 7 := lt_of_not_ge fun hge => H.2 hge (h 1 one_ne_zero)
      have hprime : p.Prime := hp.out
      interval_cases p <;> first | decide | exact (absurd hprime (by decide))
    · intro he s hs
      exact (H.1 s hs).mpr ((delta_iff _ _ _).mpr (small_test (by omega) _ _))

end K739
