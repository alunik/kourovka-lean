import K126.First
import K126.Lift

/-! Sums of the second edge count on a single slice of the shift map. -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace K126.Detector
variable {G : Type} [Group G] {π : F →* G} (d : Detector π)

/-- The first-order part of a detector is the regular crossed homomorphism. -/
private def liftD : F →* First.G G :=
  MonoidHom.mk' (fun w => ⟨Multiplicative.ofAdd
    (Finsupp.ofSupportFinite (d.d w) (d.finite w)), π w⟩) (by
      intro x y
      apply SemidirectProduct.ext
      · apply Multiplicative.toAdd.injective
        change Finsupp.ofSupportFinite (d.d (x * y)) _ =
          Finsupp.ofSupportFinite (d.d x) _ + First.tr (π x) (Finsupp.ofSupportFinite (d.d y) _)
        ext i
        rw [Finsupp.add_apply, First.tr_apply]
        exact d.mul x y i
      · exact map_mul π x y)

private theorem lamp_eq (w : F) (h : G) :
    First.lamp (First.word π w) h = d.d w h := by
  have he : First.word π = d.liftD := by
    apply FreeGroup.ext_hom
    intro i
    rw [First.word, FreeGroup.lift_apply_of]
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      change Finsupp.single (1 : G) (concrete.σ (FreeGroup.of i)).toAdd =
        Finsupp.ofSupportFinite (d.d (FreeGroup.of i)) _
      ext x
      rw [Finsupp.single_apply, Finsupp.ofSupportFinite_coe]
      cases i
      · change (if (1 : G) = x then Monomial.shift a else 0) = d.d a x
        rw [Monomial.a_shift, d.at_a]
        simp [eq_comm]
      · change (if (1 : G) = x then Monomial.shift b else 0) = d.d b x
        rw [Monomial.b_shift, d.at_b, ite_self]
    · rfl
  rw [he]
  rfl

private def massAt (s : G →* Multiplicative k) (j : k) : (G →₀ k) →+ k :=
  Finsupp.liftAddHom fun h => if (s h).toAdd = j then AddMonoidHom.id k else 0

private theorem massAt_single (s : G →* Multiplicative k) (j : k) (a : G) (r : k) :
    massAt s j (Finsupp.single a r) = if (s a).toAdd = j then r else 0 := by
  rw [massAt, Finsupp.liftAddHom_apply_single]
  split <;> rfl

private theorem massAt_eq (s : G →* Multiplicative k) (j : k) (m : G →₀ k) :
    (∑ᶠ h : G, if (s h).toAdd = j then m h else 0) = massAt s j m := by
  rw [finsum_eq_sum_of_support_subset _ (s := m.support) ?_, massAt,
    Finsupp.liftAddHom_apply, Finsupp.sum]
  · apply Finset.sum_congr rfl
    intro h _
    split <;> rfl
  · intro h hh
    apply Finsupp.mem_support_iff.mpr
    intro hzero
    exact hh (by simp [hzero])

private theorem massAt_norm (s : G →* Multiplicative k) (g : G) (hg : s g ≠ 1)
    (j : k) (m : G →₀ k) :
    massAt s j (∑ i ∈ Finset.range 7, First.tr (g ^ i) m) = First.mass m := by
  rw [map_sum]
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m n hm hn =>
    simp_rw [map_add]
    rw [Finset.sum_add_distrib, hm, hn]
  | single a r =>
    have eqn (i : ℕ) : (s g ^ i * s a).toAdd = j ↔
        s g ^ i * (s a * (Multiplicative.ofAdd j)⁻¹) = 1 := by
      rw [← mul_assoc, mul_inv_eq_one]
      exact Multiplicative.toAdd.injective.eq_iff
    obtain ⟨i, hi, hx, hy⟩ := First.visit (s g) (s a * (Multiplicative.ofAdd j)⁻¹) hg
    simp_rw [First.tr_single, massAt_single, map_mul, map_pow]
    rw [First.mass_single, Finset.sum_eq_single_of_mem i hi]
    · exact ite_eq_left ((eqn i).mpr hx)
    · exact fun r' hr' hne => ite_eq_right (fun h => hne (hy r' hr' ((eqn r').mp h)))

/-- A nonzero shift visits every slice of the regular action once. -/
theorem slice (s : G →* Multiplicative k) (hs : ∀ w, s (π w) = concrete.σ w)
    (w : F) (hw : concrete.σ w ≠ 1) (j : k) :
    (∑ᶠ h : G, if (s h).toAdd = j then d.d (w ^ 7) h else 0) = (concrete.σ w).toAdd := by
  simp_rw [← d.lamp_eq (w ^ 7)]
  rw [massAt_eq, map_pow, First.lamp_pow, First.pr_word, massAt_norm]
  · exact congrArg Multiplicative.toAdd (First.total_word π w)
  · rwa [hs]

/-- Break the 49-step path into seven consecutive 7-step paths. -/
theorem cycle (w : F) (h : G) :
    d.d (w ^ 49) h =
      ∑ i ∈ Finset.range 7, d.d (w ^ 7) (((π w ^ 7) ^ i)⁻¹ * h) := by
  have steps (v : F) (n : ℕ) :
      d.d (v ^ n) h = ∑ i ∈ Finset.range n, d.d v (((π v)^i)⁻¹ * h) := by
    induction n with
    | zero =>
      have hz := d.mul 1 1 h
      simp only [one_mul, map_one, inv_one] at hz
      rw [pow_zero, Finset.range_zero, Finset.sum_empty]
      exact (add_left_cancel (hz.symm.trans (add_zero _).symm))
    | succ n ih => rw [pow_succ, d.mul, ih, map_pow, Finset.sum_range_succ]
  rw [show 49 = 7 * 7 by rfl, pow_mul, steps, map_pow]

end K126.Detector
