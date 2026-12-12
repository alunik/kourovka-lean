import K1411.Basic

noncomputable section
namespace K1411
open Polynomial Matrix

private lemma sl_mul_entry {A : Type} [CommRing A] (a b : SL₂ A) (i j : Fin 2) :
    (a * b) i j = a i 0 * b 0 j + a i 1 * b 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma up_entries {A : Type} [CommRing A] {a b : SL₂ A} {r s : A}
    (ht : b 1 0 = 0) (h : up r = a * up s * b) :
    a 0 0 = b 1 1 ∧ r = b 1 1 * b 0 1 + (b 1 1 * s + a 0 1) * b 1 1 := by
  have hd := Matrix.SpecialLinearGroup.det_coe b
  rw [Matrix.det_fin_two, ht, mul_zero, sub_zero] at hd
  have h0 := congrArg (fun g : SL₂ A => g 0 0) h
  have h1 := congrArg (fun g : SL₂ A => g 0 1) h
  simp only [sl_mul_entry] at h0 h1
  simp [up, ht] at h0 h1
  have ha : a 0 0 = b 1 1 := left_inv_eq_right_inv h0.symm hd
  rw [ha] at h1
  exact ⟨ha, h1⟩

private lemma smap_entry {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (a : SL₂ A) (i j : Fin 2) : smap f a i j = f (a i j) := rfl

private lemma emb_entry (a : G) (i j : Fin 2) :
    emb a i j = (a i j).map (algebraMap D K) := by
  unfold emb
  rw [smap_entry]
  rfl

private lemma tagged_coeff {r : Polynomial K} {k i : ℕ}
    (h : Tagged (up r) k) (hi : i ≠ 0) (hik : i ≠ k + 1) :
    ∃ d : D, r.coeff i = algebraMap D K d := by
  rcases h with ⟨a, b', ⟨b, rfl⟩, ht, h⟩
  obtain ⟨ha, h1⟩ := up_entries ht h
  simp only [emb_entry, smap_entry] at ha h1
  have hc := congrArg (fun p : Polynomial K => p.coeff 0) ha
  simp only [Polynomial.coeff_map, Polynomial.coeff_C, ite_true] at hc
  refine ⟨(a 0 1).coeff i * (a 0 0).coeff 0, ?_⟩
  rw [h1, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_C,
    ite_eq_right hi, map_mul, hc]
  simp [mark, ← Polynomial.C_pow, hik]

private lemma inv_pow_not_integral (m : ℕ) (hm : m ≠ 0) (d : D) :
    (algebraMap D K (Polynomial.X : D))⁻¹ ^ m ≠ algebraMap D K d := by
  intro h
  have hx : algebraMap D K (Polynomial.X : D) ≠ 0 := by
    exact (map_ne_zero_iff _ (IsFractionRing.injective D K)).2 Polynomial.X_ne_zero
  have hd : d * (Polynomial.X : D)^m = 1 := by
    apply IsFractionRing.injective D K
    rw [map_mul, map_pow, map_one, ← h, inv_pow, inv_mul_cancel₀ (pow_ne_zero m hx)]
  have := congrArg (Polynomial.eval (0 : ℚ)) hd
  simp [zero_pow hm] at this

theorem tagged_mark (n k : ℕ) (h : Tagged (up (mark n)) k) : n = k := by
  by_contra hne
  obtain ⟨d, hd⟩ := tagged_coeff (i := n + 1) h (by omega) (by omega)
  exact inv_pow_not_integral 2 (by decide) d
    (by simpa [mark, ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow] using hd)

theorem not_tagged_tilt (n k : ℕ) : ¬ Tagged (up (-tilt n)) k := by
  intro h
  by_cases hne : n = k
  · obtain ⟨d, hd⟩ := tagged_coeff (i := (n + 1) * 2) h (by omega) (by omega)
    have hdeg : (n + 1) * 2 ≠ n + 1 := by omega
    apply inv_pow_not_integral 1 (by decide) (-d)
    rw [pow_one, map_neg, ← hd]
    simp [tilt, mark, ← Polynomial.C_pow, ← pow_mul, hdeg]
  · obtain ⟨d, hd⟩ := tagged_coeff (i := n + 1) h (by omega) (by omega)
    have hdeg : n + 1 ≠ (n + 1) * 2 := by omega
    apply inv_pow_not_integral 2 (by decide) d
    simpa [tilt, mark, ← Polynomial.C_pow, ← pow_mul, Polynomial.coeff_C_mul_X_pow, hdeg] using hd

end K1411
