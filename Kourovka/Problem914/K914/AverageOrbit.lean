import K914.AverageLocal
import K914.PairOps

/-! # Permuting and averaging a finite orbit

A swap with prescribed final right coordinate induces a permutation on
the left factor. We use this permutation to sum differences and cancel
the group order on additive elements of coprime order.
-/

set_option autoImplicit false

namespace K914.Average

/-- In an exact product, specifying the final right coordinate induces a
permutation of the left coordinates. -/
theorem right_swap_equiv {G : Type*} [Group G] {X Y : Subgroup G} [Finite X]
    (hs : Swap X Y) (hd : Disjoint X Y) (b : G) (hb : b ∈ Y) :
    ∃ f : X ≃ X, ∀ x : X, ∃ y ∈ Y, y * x.val = (f x).val * b := by
  have h (x : X) : ∃ z : X, ∃ y ∈ Y, y * x.val = z.val * b := by
    obtain ⟨y, hy, z, hz, he⟩ := hs.symm _ x.property _ (Y.inv_mem hb)
    refine ⟨⟨z,hz⟩, y⁻¹, Y.inv_mem hy, ?_⟩
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc]
    exact mul_inv_eq_iff_eq_mul.mp he
  choose f hf using h
  have hi : Function.Injective f := by
    intro x z he
    obtain ⟨y, hy, hxy⟩ := hf x
    obtain ⟨w, hw, hzw⟩ := hf z
    have hratio : x.val * z.val⁻¹ = y⁻¹ * w := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul, hxy, he, hzw]
    have hX := X.mul_mem x.property (X.inv_mem z.property)
    have hY : x.val * z.val⁻¹ ∈ Y := hratio.symm ▸ Y.mul_mem (Y.inv_mem hy) hw
    exact Subtype.ext (mul_inv_eq_one.mp (Subgroup.disjoint_def.mp hd hX hY))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), hf⟩

variable {p : ℕ} [hp : Fact p.Prime] {P R : Type*} [Group P] [Finite P] [AddCommGroup R]

private theorem cancel_card (hP : IsPGroup p P) (s : P →* AddMonoid.End R)
    {u v : R} (hu : PairOps.AddPi {p}ᶜ u) (hv : PairOps.AddPi {p}ᶜ v) (a b : P)
    (h : Nat.card P • ((s a u - u) - (s b v - v)) = 0) : s a u - u = s b v - v := by
  let w := (s a u - u) - (s b v - v)
  have hw : PairOps.AddPi {p}ᶜ w := by
    simp only [w, sub_eq_add_neg]
    exact ((hu.map (s a)).add hu.neg).add ((hv.map (s b)).add hv.neg).neg
  have hc : (Nat.card P).Coprime (addOrderOf w) := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
    rw [hn]
    exact (hp.out.coprime_iff_not_dvd.mpr fun hd =>
      hw.2 p hp.out hd (Set.mem_singleton p)).pow_left n
  exact sub_eq_zero.mp ((nsmul_eq_zero_iff_of_coprime hc).mp ⟨h, addOrderOf_nsmul_eq_zero w⟩)

/-- A difference of two displacements on the coprime part is zero if it
is fixed by the whole group. -/
theorem moved_fixed_eq (hP : IsPGroup p P) (s : P →* AddMonoid.End R)
    {u v : R} (hu : PairOps.AddPi {p}ᶜ u) (hv : PairOps.AddPi {p}ᶜ v)
    (a b : P) (hfix : ∀ g : P, s g ((s a u - u) - (s b v - v)) =
      (s a u - u) - (s b v - v)) : s a u - u = s b v - v := by
  let : Fintype P := Fintype.ofFinite P
  have hsum (x : R) (t : P) : (∑ g : P, s g (s t x - x)) = 0 := by
    simp_rw [map_sub]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    refine Fintype.sum_equiv (Equiv.mulRight t) _ _ ?_
    intro g
    change s g (s t x) = s (g * t) x
    rw [map_mul]
    rfl
  apply cancel_card hP s hu hv a b
  rw [Nat.card_eq_fintype_card]
  calc
    _ = ∑ g : P, s g ((s a u - u) - (s b v - v)) := by
      simp only [hfix, Finset.sum_const, Finset.card_univ]
    _ = _ := by
      simp_rw [map_sub (s _) (s a u - u) (s b v - v)]
      rw [Finset.sum_sub_distrib, hsum, hsum, sub_zero]

/-- If two lists of displacements agree up to permutation, their terms
agree at every group element. -/
theorem averaged_eq (hP : IsPGroup p P) (s : P →* AddMonoid.End R)
    {u v : R} (hu : PairOps.AddPi {p}ᶜ u) (hv : PairOps.AddPi {p}ᶜ v)
    (e : P ≃ P) (he : ∀ a : P, s a u - u = s (e a) v - v) (b : P) :
    s b u - u = s b v - v := by
  let : Fintype P := Fintype.ofFinite P
  have hfix (x : R) : s b (∑ g : P, s g x) = ∑ g : P, s g x := by
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft b) _ _ ?_
    intro g
    change s b (s g x) = s (b * g) x
    rw [map_mul]
    rfl
  have hsum := Fintype.sum_equiv e (fun g => s g u - u) (fun g => s g v - v) he
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ] at hsum
  have hb := congrArg (s b) hsum
  rw [map_sub, map_sub, hfix, hfix, map_nsmul, map_nsmul] at hb
  have hdiff := congrArg₂ (· - ·) hsum hb
  rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left] at hdiff
  apply cancel_card hP s hu hv b b
  rw [Nat.card_eq_fintype_card, smul_sub, smul_sub, smul_sub, hdiff, sub_self]

end K914.Average
