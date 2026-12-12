import Arnautov.Basic

/-! Finitary rank-one automorphisms and the two transitivity lemmas. -/
noncomputable section
namespace Arnautov

/-- The rank-one perturbation of the identity has an explicit inverse. -/
private def perturb (u : V) (r : V →ₗ[ℚ] ℚ) (hr : 1 + r u ≠ 0) : V ≃ₗ[ℚ] V where
  toLinearMap := LinearMap.id + r.smulRight u
  invFun y := y - (r y / (1 + r u)) • u
  left_inv := by
    intro x
    change x + r x • u - (r (x + r x • u) / (1 + r u)) • u = x
    rw [map_add, map_smul, smul_eq_mul, ← mul_one_add, mul_div_cancel_right₀ _ hr,
      add_sub_cancel_right]
  right_inv := by
    intro y
    let c := r y / (1 + r u)
    have hc : r (y - c • u) = c := by
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_iff_eq_add, ← mul_one_add]
      exact (div_mul_cancel₀ (r y) hr).symm
    change y - c • u + r (y - c • u) • u = y
    rw [hc, sub_add_cancel]

private theorem rank_one (n : ℕ) (u : V) (r : V →ₗ[ℚ] ℚ)
    (hu : ∀ i < n, u i = 0) (hr : ∀ i < n, r (e i) = 0)
    (hfin : ∃ m, ∀ i ≥ m, r (e i) = 0) (hden : 1 + r u ≠ 0) :
    ∃ h : E, Bdd h ∧ Off (Set.Iio n) h ∧ h 0 = 0 ∧ ∀ x, h x = x + r x • u := by
  let h := (perturb u r hden).toAffineEquiv
  have hformula : ∀ x, h x = x + r x • u := fun _ => rfl
  have hoff (S : Set ℕ) (h₁ : ∀ i ∈ S, u i = 0) (h₂ : ∀ i ∈ S, r (e i) = 0) :
      Off S h := by
    constructor
    · intro i hi x
      rw [hformula, Finsupp.add_apply, Finsupp.smul_apply, h₁ i hi, smul_zero, add_zero]
    · intro i hi
      change e i + r (e i) • u = e i
      rw [h₂ i hi, zero_smul, add_zero]
  refine ⟨h, ?_, hoff _ hu hr, ?_, hformula⟩
  · obtain ⟨m, hm⟩ := hfin
    obtain ⟨k, hk⟩ := u.support.exists_nat_subset_range
    refine ⟨max k m, hoff _ ?_ ?_⟩
    · intro i hi
      by_contra hi'
      exact (not_lt_of_ge ((le_max_left k m).trans hi))
        (Finset.mem_range.mp (hk (Finsupp.mem_support_iff.mpr hi')))
    · exact fun i hi => hm i ((le_max_right k m).trans hi)
  · rw [hformula, map_zero, zero_smul, add_zero]

/-- One of x, y and x+y avoids the kernels of both evaluations. -/
private theorem avoid_two {M : Type} [Add M] (p q : M → ℚ) (x y : M)
    (hx : p x ≠ 0) (hy : q y ≠ 0)
    (hp : p (x + y) = p x + p y) (hq : q (x + y) = q x + q y) :
    ∃ w : M, (w = x ∨ w = y ∨ w = x + y) ∧ p w ≠ 0 ∧ q w ≠ 0 := by
  by_cases hqx : q x = 0
  · by_cases hpy : p y = 0
    · refine ⟨x + y, .inr (.inr rfl), ?_, ?_⟩
      · rw [hp, hpy, add_zero]
        exact hx
      · rw [hq, hqx, zero_add]
        exact hy
    · exact ⟨y, .inr (.inl rfl), hpy, hy⟩
  · exact ⟨x, .inl rfl, hx, hqx⟩

private theorem nonzero_coordinate (x : V) (hx : x ≠ 0) : ∃ i, x i ≠ 0 := by
  by_contra h
  apply hx
  apply Finsupp.ext
  intro i
  exact Classical.byContradiction (fun hi => h ⟨i, hi⟩)

private theorem nonzero_evaluation (d : V →ₗ[ℚ] ℚ) (hd : d ≠ 0) : ∃ i, d (e i) ≠ 0 := by
  by_contra h
  apply hd
  apply Finsupp.lhom_ext
  intro i a
  have hi : d (e i) = 0 := Classical.byContradiction (fun hn => h ⟨i, hn⟩)
  have hs : Finsupp.single i a = a • e i := by simp [e]
  rw [hs, map_smul, hi, smul_zero]
  rfl

/-- Any two nonzero tail vectors lie in a single orbit. -/
theorem move_vec (n : ℕ) (x y : V) (hx : ∀ i < n, x i = 0) (hy : ∀ i < n, y i = 0)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ∃ h : E, Bdd h ∧ Off (Set.Iio n) h ∧ h 0 = 0 ∧ h x = y := by
  obtain ⟨i, hi⟩ := nonzero_coordinate x hx0
  obtain ⟨j, hj⟩ := nonzero_coordinate y hy0
  have hni : n ≤ i := le_of_not_gt (fun lt => hi (hx i lt))
  have hnj : n ≤ j := le_of_not_gt (fun lt => hj (hy j lt))
  obtain ⟨p, hp, hpx, hpy⟩ := avoid_two (fun a : V →ₗ[ℚ] ℚ => a x) (fun a => a y)
    (Finsupp.lapply i) (Finsupp.lapply j) hi hj rfl rfl
  let r := (p x)⁻¹ • p
  have hrx : r x = 1 := inv_mul_cancel₀ hpx
  have hr (k : ℕ) (hki : k ≠ i) (hkj : k ≠ j) : r (e k) = 0 := by
    have hp0 : p (e k) = 0 := by
      rcases hp with hp | hp | hp <;> simp [hp, e, hki, hkj]
    exact show (p x)⁻¹ * p (e k) = 0 by rw [hp0, mul_zero]
  have h₁ (k : ℕ) (hk : k < n) : (y - x) k = 0 := by
    rw [Finsupp.sub_apply, hy k hk, hx k hk, sub_zero]
  have h₂ (k : ℕ) (hk : k < n) : r (e k) = 0 :=
    hr k (ne_of_lt (hk.trans_le hni)) (ne_of_lt (hk.trans_le hnj))
  have hfin : ∃ m, ∀ k ≥ m, r (e k) = 0 := by
    refine ⟨max i j + 1, fun k hk => hr k ?_ ?_⟩
    · exact ne_of_gt (lt_of_le_of_lt (le_max_left i j) (Nat.lt_of_succ_le hk))
    · exact ne_of_gt (lt_of_le_of_lt (le_max_right i j) (Nat.lt_of_succ_le hk))
  have hden : 1 + r (y - x) ≠ 0 := by
    rw [map_sub, hrx, add_sub_cancel]
    exact mul_ne_zero (inv_ne_zero hpx) hpy
  obtain ⟨h, hb, ho, h0, hh⟩ := rank_one n (y - x) r h₁ h₂ hfin hden
  refine ⟨h, hb, ho, h0, ?_⟩
  rw [hh, hrx, one_smul, add_sub_cancel]

/-- Doubling one tail basis vector already changes the coordinate sum. -/
theorem exists_mover (n : ℕ) :
    ∃ h : E, Bdd h ∧ Off (Set.Iio n) h ∧ h 0 = 0 ∧ ∃ x, f (h x) ≠ f x := by
  have he (i : ℕ) (hi : i < n) : e n i = 0 := Finsupp.single_eq_of_ne (ne_of_lt hi)
  have he0 : e n ≠ 0 := by
    intro h
    have := f_e n
    rw [h, map_zero] at this
    exact zero_ne_one this
  have he' (i : ℕ) (hi : i < n) : ((2 : ℚ) • e n) i = 0 := by
    rw [Finsupp.smul_apply, he i hi, smul_zero]
  obtain ⟨h, hb, ho, h0, hh⟩ := move_vec n (e n) ((2 : ℚ) • e n) he he' he0
    (smul_ne_zero two_ne_zero he0)
  refine ⟨h, hb, ho, h0, e n, ?_⟩
  rw [hh, map_smul, f_e, smul_eq_mul, mul_one]
  rw [← one_add_one_eq_two, add_ne_left]
  exact one_ne_zero

/-- The stabilizer of the sum functional is transitive on nonzero finitely
supported tail functionals. A spare coordinate lets us work inside its kernel. -/
theorem move_dual (n : ℕ) (d d' : V →ₗ[ℚ] ℚ)
    (hd : ∀ i < n, d (e i) = 0) (hd' : ∀ i < n, d' (e i) = 0)
    (hfin : ∃ m, ∀ i ≥ m, d (e i) = 0 ∧ d' (e i) = 0)
    (hne : d ≠ 0) (hne' : d' ≠ 0) :
    ∃ h : E, Bdd h ∧ Off (Set.Iio n) h ∧ h 0 = 0 ∧
      (∀ v, f (h v) = f v) ∧ ∀ v, d (h v) = d' v := by
  obtain ⟨i, hi⟩ := nonzero_evaluation d hne
  obtain ⟨j, hj⟩ := nonzero_evaluation d' hne'
  obtain ⟨m, hm⟩ := hfin
  let k := max m n
  have hni : n ≤ i := le_of_not_gt (fun lt => hi (hd i lt))
  have hnj : n ≤ j := le_of_not_gt (fun lt => hj (hd' j lt))
  have hnk : n ≤ k := le_max_right m n
  obtain ⟨hk, hk'⟩ := hm k (le_max_left m n)
  have hx : d (e i - e k) ≠ 0 := by rw [map_sub, hk, sub_zero]; exact hi
  have hy : d' (e j - e k) ≠ 0 := by rw [map_sub, hk', sub_zero]; exact hj
  obtain ⟨w, hw, hdw, hdw'⟩ := avoid_two d d' (e i - e k) (e j - e k)
    hx hy (map_add d _ _) (map_add d' _ _)
  have hfw : f w = 0 := by
    rcases hw with hw | hw | hw <;> simp [hw]
  let u := (d w)⁻¹ • w
  have hdu : d u = 1 := by
    unfold u
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hdw]
  have hfu : f u = 0 := by
    unfold u
    rw [map_smul, hfw, smul_zero]
  have hu (a : ℕ) (ha : a < n) : u a = 0 := by
    have hi' : e i a = 0 := Finsupp.single_eq_of_ne (ne_of_lt (ha.trans_le hni))
    have hj' : e j a = 0 := Finsupp.single_eq_of_ne (ne_of_lt (ha.trans_le hnj))
    have hk'' : e k a = 0 := Finsupp.single_eq_of_ne (ne_of_lt (ha.trans_le hnk))
    rcases hw with hw | hw | hw <;> simp [u, hw, hi', hj', hk'']
  have hr (a : ℕ) (ha : a < n) : (d' - d) (e a) = 0 := by
    rw [LinearMap.sub_apply, hd' a ha, hd a ha, sub_zero]
  have hrfin : ∃ m, ∀ a ≥ m, (d' - d) (e a) = 0 := by
    refine ⟨m, fun a ha => ?_⟩
    rw [LinearMap.sub_apply, (hm a ha).1, (hm a ha).2, sub_zero]
  have hden : 1 + (d' - d) u ≠ 0 := by
    rw [LinearMap.sub_apply, hdu, add_sub_cancel]
    change d' ((d w)⁻¹ • w) ≠ 0
    rw [map_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hdw) hdw'
  obtain ⟨h, hb, ho, h0, hh⟩ := rank_one n u (d' - d) hu hr hrfin hden
  refine ⟨h, hb, ho, h0, ?_, ?_⟩
  · intro v
    rw [hh, map_add, map_smul, hfu, smul_zero, add_zero]
  · intro v
    rw [hh, map_add, map_smul, hdu, smul_eq_mul, mul_one, LinearMap.sub_apply, add_sub_cancel]

end Arnautov
