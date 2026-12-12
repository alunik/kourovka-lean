import K937.Basic

/-! The Artin–Schreier norm and the corresponding extension valuation. -/

namespace K937.Quad

open QuadraticAlgebra

variable {F : DV} {a : F.K}

/-- Write elements of the extension as pairs in the basis (1,z), where (z^2=z+a). -/
abbrev Q (F : DV) (a : F.K) := QuadraticAlgebra F.K a 1

theorem norm_formula (x : Q F a) :
    x.norm = x.re * x.re + x.re * x.im + a * x.im * x.im := by
  rw [norm_def, one_mul, CharTwo.sub_eq_add]

theorem norm_plus (x y : Q F a) :
    (x+y).norm = x.norm + y.norm + (x.re * y.im + y.re * x.im) := by
  rw [norm_formula, norm_formula, norm_formula, re_add, im_add, CharTwo.add_mul_self,
    mul_assoc a, CharTwo.add_mul_self]
  ring

/-- The two potential leading terms have opposite parities. The mixed term
has strictly larger valuation than the one that leads. -/
theorem norm_ge (ha : a ≠ 0) (hm : F.v a < 0) (ho : Odd (F.v a))
    {x : Q F a} {i : ℤ} :
    F.Ge x.norm i ↔ (x.re = 0 ∨ i ≤ 2 * F.v x.re) ∧
      (x.im = 0 ∨ i ≤ F.v a + 2 * F.v x.im) := by
  rw [norm_formula]
  by_cases hu : x.re = 0
  · by_cases hv : x.im = 0
    · simp [hu, hv, DV.Ge]
    · simp [hu, hv, DV.Ge, ha, F.mul (mul_ne_zero ha hv) hv, F.mul ha hv]
      omega
  by_cases hv : x.im = 0
  · simp [hu, hv, DV.Ge, F.mul hu hu]
    omega
  have h₁ := F.mul hu hu
  have h₂ := F.mul (mul_ne_zero ha hv) hv
  have h₃ := F.mul ha hv
  have h₄ := F.mul hu hv
  obtain ⟨k,hk⟩ := ho
  by_cases h : 2 * F.v x.re < F.v a + 2 * F.v x.im
  · have hl : F.Ge (x.re * x.im + a * x.im * x.im) (F.v (x.re * x.re) + 1) :=
      F.ge_add (Or.inr (by omega)) (Or.inr (by omega))
    rw [add_assoc]
    obtain ⟨hn, he⟩ := F.val_add (mul_ne_zero hu hu) hl
    simp only [DV.Ge, hn, he, hu, hv, false_or]
    omega
  · have hl : F.Ge (x.re * x.re + x.re * x.im) (F.v (a * x.im * x.im) + 1) :=
      F.ge_add (Or.inr (by omega)) (Or.inr (by omega))
    rw [add_comm _ (a * x.im * x.im)]
    obtain ⟨hn, he⟩ := F.val_add (mul_ne_zero (mul_ne_zero ha hv) hv) hl
    simp only [DV.Ge, hn, he, hu, hv, false_or]
    omega

theorem norm_ne (ha : a ≠ 0) (hm : F.v a < 0) (ho : Odd (F.v a))
    {x : Q F a} (hx : x ≠ 0) : x.norm ≠ 0 := by
  intro hn
  have h (i : ℤ) := (norm_ge ha hm ho (x := x) (i := i)).mp (Or.inl hn)
  apply hx
  apply QuadraticAlgebra.ext
  · exact (h (2 * F.v x.re + 1)).1.resolve_right (by omega)
  · exact (h (F.v a + 2 * F.v x.im + 1)).2.resolve_right (by omega)

theorem no_root (ha : a ≠ 0) (hm : F.v a < 0) (ho : Odd (F.v a)) :
    ∀ t : F.K, t ^ 2 ≠ a + 1 * t := by
  intro t ht
  apply norm_ne ha hm ho (x := ⟨t, 1⟩) (by simp [QuadraticAlgebra.ext_iff])
  change t * t + 1 * t * 1 - a * 1 * 1 = 0
  rw [← sq, ht, mul_one, mul_one, mul_one, CharTwo.add_cancel_right, sub_self]

/-- The mixed term in the polarization of the norm. -/
theorem polar_ge (ha : a ≠ 0) (hm : F.v a < 0) (ho : Odd (F.v a))
    {x y : Q F a} {i j : ℤ} (hx : F.Ge x.norm i) (hy : F.Ge y.norm i)
    (hij : 2 * j ≤ 2 * i - F.v a + 1) :
    F.Ge (x.re * y.im) j := by
  rcases ((norm_ge ha hm ho).mp hx).1 with hu | hu
  · rw [hu, zero_mul]
    exact F.ge_zero _
  rcases ((norm_ge ha hm ho).mp hy).2 with hv | hv
  · rw [hv, mul_zero]
    exact F.ge_zero _
  exact F.ge_mono (F.ge_mul (F.ge_self x.re) (F.ge_self y.im)) (by omega)

end K937.Quad
