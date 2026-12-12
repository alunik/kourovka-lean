import K1411.Basic

noncomputable section
namespace K1411
open Matrix

private theorem up_mem_gen {A : Type} [CommRing A] (a : A) :
    up a ∈ elementary A :=
  Subgroup.subset_closure (Or.inl ⟨a, rfl⟩)

private theorem lo_mem_gen {A : Type} [CommRing A] (a : A) :
    lo a ∈ elementary A :=
  Subgroup.subset_closure (Or.inr ⟨a, rfl⟩)

private theorem gen_mul_apply {A : Type} [CommRing A] (g h : SL₂ A) (i j : Fin 2) :
    (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  change (g.1 * h.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- Four row additions suffice for an upper triangular matrix of determinant one. -/
private theorem upper_mem_gen {A : Type} [CommRing A] (g : SL₂ A) (hc : g 1 0 = 0) :
    g ∈ elementary A := by
  have had : g 0 0 * g 1 1 = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at h
    exact h
  have heq :
      lo (-(g 1 1)) * up (g 0 0 - 1) * lo 1 * up (g 1 1 * (g 0 1 + 1) - 1) = g := by
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_
    simp only [gen_mul_apply]
    fin_cases i <;> fin_cases j <;> simp [lo, up, hc]
    · linear_combination (g 0 1 + 1) * had
    · linear_combination -had
    · linear_combination -g 1 1 * (g 0 1 + 1) * had
  rw [← heq]
  exact (elementary A).mul_mem
    ((elementary A).mul_mem ((elementary A).mul_mem (lo_mem_gen _) (up_mem_gen _))
      (lo_mem_gen _)) (up_mem_gen _)

/-- Apply a signed row interchange after dividing the top entry by the bottom entry. -/
theorem elementary_euclidean (A : Type) [EuclideanDomain A] : elementary A = ⊤ := by
  have red : ∀ c : A, ∀ g : SL₂ A, g 1 0 = c → g ∈ elementary A := by
    intro c
    induction c using (@EuclideanDomain.r_wellFounded A _).induction with
    | h c ih =>
      intro g hc
      by_cases hz : c = 0
      · exact upper_mem_gen g (hc.trans hz)
      let w : SL₂ A := up (-1) * lo 1 * up (-(1 + g 0 0 / c))
      have hw : w ∈ elementary A :=
        (elementary A).mul_mem ((elementary A).mul_mem (up_mem_gen _) (lo_mem_gen _))
          (up_mem_gen _)
      have hr : (w * g) 1 0 = g 0 0 % c := by
        simp only [w, gen_mul_apply]
        simp [up, lo, hc, EuclideanDomain.mod_eq_sub_mul_div]
        ring
      have hred := ih (g 0 0 % c) (EuclideanDomain.mod_lt _ hz) (w * g) hr
      simpa only [inv_mul_cancel_left] using
        (elementary A).mul_mem ((elementary A).inv_mem hw) hred
  exact top_unique fun g _ ↦ red (g 1 0) g rfl

theorem elementary_poly (F : Type) [Field F] : elementary (Polynomial F) = ⊤ :=
  elementary_euclidean _

private theorem map_elementary_gen {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    elementary A ≤ (elementary B).comap (smap f) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · change smap f (up a) ∈ elementary B
    have h : smap f (up a) = up (f a) := by
      ext i j
      change f (up a i j) = up (f a) i j
      fin_cases i <;> fin_cases j <;> simp [up]
    rw [h]
    exact up_mem_gen _
  · change smap f (lo a) ∈ elementary B
    have h : smap f (lo a) = lo (f a) := by
      ext i j
      change f (lo a i j) = lo (f a) i j
      fin_cases i <;> fin_cases j <;> simp [lo]
    rw [h]
    exact lo_mem_gen _

/-- Specialization has an elementary section because ℚ[X] is Euclidean. -/
theorem spec_sup : elementary R ⊔ spec.ker = ⊤ := by
  apply top_unique
  intro g _
  let s := smap (Polynomial.C : D →+* R)
  have hs : spec (s (spec g)) = spec g := by
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_
    change Polynomial.eval 0 (Polynomial.C (spec g i j)) = spec g i j
    exact Polynomial.eval_C
  have he : s (spec g) ∈ elementary R := by
    apply map_elementary_gen (Polynomial.C : D →+* R)
    rw [elementary_poly ℚ]
    exact Subgroup.mem_top _
  have hk : (s (spec g))⁻¹ * g ∈ spec.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]
  have hsup : s (spec g) * ((s (spec g))⁻¹ * g) ∈ elementary R ⊔ spec.ker :=
    (elementary R ⊔ spec.ker).mul_mem
      ((show elementary R ≤ elementary R ⊔ spec.ker from le_sup_left) he)
      ((show spec.ker ≤ elementary R ⊔ spec.ker from le_sup_right) hk)
  simpa only [mul_inv_cancel_left] using hsup

end K1411
