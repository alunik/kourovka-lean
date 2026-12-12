import K1616.Defs

/-!
A linear representation for all powers of a polynomial without constant term.
A state records the remaining suffix of one chosen monomial. Reading its first
letter incurs the coefficient and a factor of the central indeterminate.
Subsequent letters simply shorten the suffix.
-/

noncomputable section
open scoped Classical
namespace K1616
namespace Automaton

private structure States (f : Poly) where
  d : ℕ
  label : Fin d → Word
  start : Fin d
  initial : label start = 1
  inj : Function.Injective label
  cover : ∀ (c : Bool) (w : Word), f.coeff (FreeMonoid.of c * w) ≠ 0 →
    ∃ i, label i = w
  tail : ∀ i, label i ≠ 1 → ∃ (c : Bool) (j : Fin d), label i = FreeMonoid.of c * label j

private theorem states_exist (f : Poly) : Nonempty (States f) := by
  let D := f.coeff.support.sup FreeMonoid.length
  let S := {w : Word // w.length ≤ D}
  let _ : Fintype S := (List.finite_length_le Bool D).fintype
  let d := Fintype.card S
  let e : Fin d ≃ S := (Fintype.equivFin S).symm
  let s : Fin d → Word := fun i => (e i).val
  have enumerates : ∀ w : Word, w.length ≤ D → ∃ i, s i = w := by
    intro w hw
    exact ⟨e.symm ⟨w, hw⟩, congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)⟩
  obtain ⟨o, ho⟩ := enumerates 1 (by simp)
  refine ⟨⟨d, s, o, ho, ?_, ?_, ?_⟩⟩
  · exact fun i j hij => e.injective (Subtype.ext hij)
  · intro c w hw
    have h : (FreeMonoid.of c * w).length ≤ D :=
      Finset.le_sup (f := FreeMonoid.length) (Finsupp.mem_support_iff.mpr hw)
    rw [FreeMonoid.length_mul, FreeMonoid.length_of] at h
    exact enumerates w (by omega)
  · intro i hi
    have h : (s i).length ≤ D := (e i).property
    generalize s i = w at hi h ⊢
    cases w using FreeMonoid.casesOn with
    | one => exact (hi rfl).elim
    | of_mul c u =>
      rw [FreeMonoid.length_mul, FreeMonoid.length_of] at h
      obtain ⟨j, hj⟩ := enumerates u (by omega)
      exact ⟨c, j, by rw [hj]⟩

private theorem letter_eq (a b : Bool) (s t : Word) :
    FreeMonoid.of a * s = FreeMonoid.of b * t ↔ a = b ∧ s = t := by
  rw [← FreeMonoid.toList.injective.eq_iff, FreeMonoid.toList_of_mul,
    FreeMonoid.toList_of_mul, List.cons.injEq, FreeMonoid.toList.injective.eq_iff]

private theorem constant_mul (x y : Poly) :
    (x * y).coeff 1 = x.coeff 1 * y.coeff 1 := by
  rw [MonoidAlgebra.coeff_mul_antidiag x y 1 {(1,1)}]
  · simp
  · rintro ⟨u,v⟩
    simp only [Finset.mem_singleton, Prod.mk.injEq, ← FreeMonoid.length_eq_zero,
      FreeMonoid.length_mul, Nat.add_eq_zero_iff]

private theorem strip (a c : Bool) (s w : Word) (g : Poly) :
    (mon (FreeMonoid.of a * s) * g).coeff (FreeMonoid.of c * w) =
      if a = c then (mon s * g).coeff w else 0 := by
  have hm : mon (FreeMonoid.of a * s) =
      MonoidAlgebra.single (FreeMonoid.of a) (1 : ℚ) * mon s := by
    simp [mon]
  rw [hm, mul_assoc]
  split_ifs with ha
  · subst a
    rw [MonoidAlgebra.coeff_single_mul_mul, one_mul]
  · apply MonoidAlgebra.coeff_single_mul_of_forall_mul_ne
    intro t h
    exact ha ((letter_eq a c t w).mp h).1

variable {f : Poly} (q : States f)

/-- Each nonempty support word has a unique first letter and a unique suffix state. -/
private theorem decompose (hf : f.coeff 1 = 0) :
    f = ∑ c : Bool, ∑ i : Fin q.d,
      f.coeff (FreeMonoid.of c * q.label i) • mon (FreeMonoid.of c * q.label i) := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro w
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, mon, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  cases w using FreeMonoid.casesOn with
  | one => simp [hf]
  | of_mul b w =>
    simp only [letter_eq]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · by_cases h : ∃ i, q.label i = w
      · obtain ⟨j, hj⟩ := h
        subst w
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
        · simp
        · intro i _ hij
          simp [q.inj.ne hij]
      · have hz : f.coeff (FreeMonoid.of b * w) = 0 := by
          by_contra hn
          exact h (q.cover b w hn)
        push Not at h
        simp [hz, h]
    · intro c _ hcb
      simp [hcb]

private theorem start_step (hf : f.coeff 1 = 0) (c : Bool) (w : Word) (g : Poly) :
    (∑ i : Fin q.d, f.coeff (FreeMonoid.of c * q.label i) *
      (mon (q.label i) * g).coeff w) = (f * g).coeff (FreeMonoid.of c * w) := by
  conv_rhs => rw [decompose q hf]
  simp only [Finset.sum_mul, smul_mul_assoc, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, strip]
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · simp
  · intro b _ hbc
    simp [hbc]

private def transition (c : Bool) : Mat q.d :=
  Matrix.of fun i j =>
    if q.label i = 1 then
      Polynomial.X * Polynomial.C (f.coeff (FreeMonoid.of c * q.label j))
    else if q.label i = FreeMonoid.of c * q.label j then 1 else 0

/-- The entry from state i to the empty state records the prescribed suffix
followed by any number of copies of f. -/
private theorem run (hf : f.coeff 1 = 0) (w : Word) :
    ∀ (i : Fin q.d) (n : ℕ),
      ((FreeMonoid.lift (transition q) w) i q.start).coeff n =
        (mon (q.label i) * f ^ n).coeff w := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    intro i n
    rw [map_one, Matrix.one_apply]
    cases n with
    | zero =>
      have hi : q.label i = 1 ↔ i = q.start :=
        ⟨fun h => q.inj (h.trans q.initial.symm), fun h => h ▸ q.initial⟩
      by_cases he : i = q.start <;>
        simp [he, mon, hi, q.initial]
    | succ n =>
      rw [constant_mul, pow_succ', constant_mul, hf]
      split <;> simp [Polynomial.coeff_one]
  | of_mul c w ih =>
    intro i n
    rw [map_mul, FreeMonoid.lift_eval_of, Matrix.mul_apply, Polynomial.finsetSum_coeff]
    by_cases hi : q.label i = 1
    · have hm : mon (q.label i) = 1 := by rw [hi]; rfl
      rw [hm, one_mul]
      simp only [transition, Matrix.of_apply, ite_eq_left hi, mul_assoc]
      cases n with
      | zero =>
        simp [MonoidAlgebra.one_def]
      | succ n =>
        simp only [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, ih]
        rw [pow_succ']
        exact start_step q hf c w (f ^ n)
    · obtain ⟨b, j, hj⟩ := q.tail i hi
      simp only [transition, Matrix.of_apply, ite_eq_right hi]
      rw [hj, strip]
      by_cases hbc : b = c
      · subst b
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
        · simp [ih]
        · intro k _ hkj
          have hn : FreeMonoid.of c * q.label j ≠ FreeMonoid.of c * q.label k :=
            fun h => hkj (q.inj (mul_left_cancel h).symm)
          simp [hn]
      · simp [letter_eq, hbc]

end Automaton

/-- One finite transfer matrix pair recognizes the coefficients of all powers of f. -/
theorem recognize (f : Poly) (hf : f.coeff 1 = 0) :
    ∃ d : ℕ, ∃ M : Bool → Mat d, ∃ i : Fin d, ∀ (w : Word) (n : ℕ),
      ((FreeMonoid.lift M w) i i).coeff n = (f ^ n).coeff w := by
  obtain ⟨q⟩ := Automaton.states_exist f
  refine ⟨q.d, Automaton.transition q, q.start, ?_⟩
  intro w n
  have hm : mon (q.label q.start) = 1 := by rw [q.initial]; rfl
  simpa only [hm, one_mul] using Automaton.run q hf w q.start n

end K1616
