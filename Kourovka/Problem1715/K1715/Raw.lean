import K1715.Base

namespace K1715

variable {n : ℕ}

/- The executable comparison uses counts on Fin n. Finitely supported exponent
vectors are only needed in the proofs connecting these counts to coefficients. -/
private noncomputable def powers : List (Fin n) → (Fin n →₀ ℕ)
  | [] => 0
  | i :: l => Finsupp.single i 1 + powers l

private theorem powers_apply (l : List (Fin n)) (i : Fin n) :
    powers l i = l.count i := by
  induction l with
  | nil => simp [powers]
  | cons j l ih =>
    by_cases h : j = i
    · subst j
      simp [powers, ih, Nat.add_comm]
    · simp [powers, ih, h, Ne.symm h]

private theorem term_eq (r : ℤ) (l : List (Fin n)) :
    (MvPolynomial.C r * (l.map MvPolynomial.X).prod : Poly n) =
      MvPolynomial.monomial (powers l) r := by
  induction l with
  | nil => simp [powers]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, mul_left_comm, ih, powers,
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

private theorem coeff_cons (d : Fin n →₀ ℕ) (t : ℤ × List (Fin n)) (a : Raw n) :
    (denote (t :: a)).coeff d =
      (if powers t.2 = d then t.1 else 0) + (denote a).coeff d := by
  simp only [denote, List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, term_eq, MvPolynomial.coeff_monomial]

private theorem coeff_absent (d : Fin n →₀ ℕ) (a : Raw n)
    (h : ∀ t ∈ a, powers t.2 ≠ d) : (denote a).coeff d = 0 := by
  induction a with
  | nil => simp [denote]
  | cons t a ih =>
    rw [List.forall_mem_cons] at h
    rw [coeff_cons, ite_eq_right h.1, ih h.2, zero_add]

private def rawCoeff (l : List (Fin n)) (a : Raw n) : ℤ :=
  (a.map fun t => if ∀ i : Fin n, t.2.count i = l.count i then t.1 else 0).sum

private theorem rawCoeff_eq (l : List (Fin n)) (a : Raw n) :
    rawCoeff l a = (denote a).coeff (powers l) := by
  induction a with
  | nil => simp [rawCoeff, denote]
  | cons t a ih =>
    have e : (∀ i : Fin n, t.2.count i = l.count i) ↔ powers t.2 = powers l := by
      simp only [Finsupp.ext_iff, powers_apply]
    rw [coeff_cons, ← ih]
    simp only [rawCoeff, List.map_cons, List.sum_cons, e]

/-- Compare the total coefficients at each monomial occurring in either input. -/
def rawEq (a b : Raw n) : Bool :=
  (a ++ b).all fun t => decide (rawCoeff t.2 a = rawCoeff t.2 b)

theorem rawEq_iff (a b : Raw n) : rawEq a b = true ↔ denote a = denote b := by
  simp only [rawEq, List.all_eq_true, decide_eq_true_eq, rawCoeff_eq]
  constructor
  · intro h
    apply MvPolynomial.ext
    intro d
    by_cases hd : ∃ t ∈ a ++ b, powers t.2 = d
    · obtain ⟨t, ht, rfl⟩ := hd
      exact h t ht
    · rw [coeff_absent d a (fun t ht he => hd ⟨t, List.mem_append_left b ht, he⟩),
        coeff_absent d b (fun t ht he => hd ⟨t, List.mem_append_right a ht, he⟩)]
  · intro h t _
    rw [h]

/-- Evaluate the input terms directly modulo j + 2. -/
def rawEval (j : ℕ) (z : Fin n → ZMod (j + 2)) (a : Raw n) : ZMod (j + 2) :=
  (a.map fun t => (t.1 : ZMod (j + 2)) * (t.2.map z).prod).sum

theorem rawEval_eq (j : ℕ) (z : Fin n → ZMod (j + 2)) (a : Raw n) :
    rawEval j z a =
      MvPolynomial.eval₂Hom (Int.castRingHom (ZMod (j + 2))) z (denote a) := by
  simp only [rawEval, denote, map_list_sum, map_mul, map_list_prod, List.map_map,
    Function.comp_def, MvPolynomial.eval₂Hom_C, Int.coe_castRingHom]
  simp

end K1715
