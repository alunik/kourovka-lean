import K739.Criterion
import K739.Exception

namespace K739

/-- Both conclusions for the standard projective quotient in problem 7.39.
The last implication excludes all primes at least seven from the set in (a). -/
theorem mennicke_both :
    ∀ (p : ℕ) [Fact p.Prime],
      (∀ (s : ZMod p) (hs : s ≠ 0),
        Finite (Abelianization (quotientMap s hs).ker) ↔ delta p s.val (2 / s).val ≠ 0) ∧
      (7 ≤ p → ¬ Finite (Abelianization (quotientMap (1 : ZMod p) one_ne_zero).ker)) := by
  intro p hp
  exact ⟨mennicke, exceptional_one⟩

/-- The actual set asked about in (a) is finite. -/
theorem finite_primes : Set.Finite {p : ℕ | ∃ _hp : Fact p.Prime,
    ∀ (s : ZMod p) (hs : s ≠ 0), Finite (Abelianization (quotientMap s hs).ker)} := by
  apply (Set.finite_Iio 7).subset
  rintro p ⟨hp, h⟩
  exact lt_of_not_ge fun hge => exceptional_one hge (h 1 one_ne_zero)

end K739
