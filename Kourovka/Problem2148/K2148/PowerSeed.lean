import K2148.Deep
import K2148.Orientation

/-!
# Starting the filling sequence from a positive power of the commutator

The Brooks quasimorphism distinguishes all powers of the commutator
and separates each positive power from the conjugacy class of its inverse.
If the initial marking is for a power, the central twist must use the full
exponent of the original commutator.
-/

namespace K2148

theorem seed_direction :
    let h := QuotientGroup.mk' (⊥ : Subgroup Ground) (proj (a₀*b₀*a₀⁻¹*b₀⁻¹))
    (∀ j : ℤ, h ^ j = 1 → j = 0) ∧ Orientation h := by
  let c := proj (a₀*b₀*a₀⁻¹*b₀⁻¹)
  let π := QuotientGroup.mk' (⊥ : Subgroup Ground)
  have hinj : Function.Injective π := by
    apply (injective_iff_map_eq_one _).mpr
    intro w hw
    exact Subgroup.mem_bot.mp ((QuotientGroup.eq_one_iff _).mp hw)
  obtain ⟨q, D, hq, hab⟩ := brooks
  have hc : q c = 1 := by simpa [c] using hab
  change (∀ j : ℤ, π c ^ j = 1 → j = 0) ∧ Orientation (π c)
  constructor
  · intro j hj
    rw [← map_zpow, ← map_one π] at hj
    have h := congrArg q (hinj hj)
    rw [hq.hom, hc, mul_one, hq.one] at h
    exact_mod_cast h
  · intro g n hn hconj
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (⊥ : Subgroup Ground) g
    change π t * π c ^ n * (π t)⁻¹ = (π c ^ n)⁻¹ at hconj
    rw [← map_pow, ← map_inv, ← map_mul, ← map_mul, ← map_inv] at hconj
    have h := congrArg q (hinj hconj)
    rw [hq.conj, hq.inv, ← zpow_natCast, hq.hom, hc, mul_one, Int.cast_natCast] at h
    linarith [show (0 : ℝ) < n by exact_mod_cast hn]

private theorem first_power_filling {E : Type} [Group E] {z a b : E}
    {A : Subgroup E → Prop} {q : E → ℝ} {D : ℝ} {m : ℕ} (hm : 0 < m)
    (hq : HQ q D) (hz : q z = 1) (hc : ∀ t, Commute t z)
    (hab : q (a*b*a⁻¹*b⁻¹) = 1)
    (hav : Available A ⊥ z ((a*b*a⁻¹*b⁻¹) ^ m)) :
    ∃ N : Subgroup E, N.Normal ∧ A N ∧ DerivedPower N z ∧ Estimate N z (D+1) := by
  let h := a*b*a⁻¹*b⁻¹
  have hbot : ∀ x y : E, x⁻¹*y ∈ (⊥ : Subgroup E) → q x = q y := by
    intro x y hxy
    rw [Subgroup.mem_bot, inv_mul_eq_one] at hxy
    rw [hxy]
  have hzero : ∀ n : ℕ, |q ((h^m)^n*z^(-((m*n : ℕ) : ℤ)))| ≤ 1/2 := by
    intro n
    rw [← pow_mul, hq.add_of_commute ((hc _).zpow_right _), ← zpow_natCast,
      hq.hom, hq.hom, hz, show q h = 1 from hab, Int.cast_neg]
    simp
  obtain ⟨n, hn, hA, he⟩ := hav.choose_depth hq hz hbot (show (0 : ℝ) < 1 from one_pos)
    (fun n => -((m*n : ℕ) : ℤ)) hzero
  rw [← pow_mul] at hA he
  exact ⟨_, inferInstanceAs (adjoin ⊥ (h^(m*n)*z^(-((m*n : ℕ) : ℤ)))).Normal, hA,
    derived_after_first a b z (m*n) (Nat.mul_pos hm hn), he⟩

/-- A marking for any positive power suffices at the first stage. -/
theorem of_power_bases {A : Subgroup Ground → Prop} {m : ℕ} (hm : 0 < m)
    (hi : Deep A ⊥ ((proj (a₀*b₀*a₀⁻¹*b₀⁻¹)) ^ m))
    (hs : ∀ (P : Subgroup Ground) [P.Normal], A P →
      ∀ f : Ground →* Ground, Function.Injective ((QuotientGroup.mk' P).comp f) →
        ∃ w, w ≠ 1 ∧ Deep A P (f w)) : Counterexample := by
  have hfirst : Available (A ∘ shadow) ⊥ z₀ ((a₀*b₀*a₀⁻¹*b₀⁻¹) ^ m) := by
    refine Deep.available ?_ ?_
    · simpa only [shadow_bot, map_pow] using hi
    · intro r hr
      have he : z₀ ^ r = 1 := hr
      have he' := congrArg (fun x : Cover => x.2.toAdd) he
      simpa [z₀, Int.toAdd_zpow] using he'
  have hsupply : Supply (A ∘ shadow) z₀ := by
    intro N hN hA hz f hf
    obtain ⟨w, hw, hd⟩ := hs (shadow N) hA (proj.comp f) (projected_injective N f hf)
    exact ⟨w, hw, hd.available hz⟩
  obtain ⟨q, D, hq, hcomm⟩ := brooks
  obtain ⟨Q, hQ, hz, hab⟩ := initial_charge hq hcomm
  obtain ⟨N, hN, hA, hp, he⟩ := first_power_filling hm hQ hz central hab hfirst
  have : Countable Cover := cover_countable
  let start : Stage (A ∘ shadow) z₀ (D+2) :=
    ⟨N, hA, hp, D+1, by linarith [hq.nonneg], by linarith, he⟩
  exact iterate_fillings bavard central hsupply start

end K2148

#print axioms K2148.seed_direction
#print axioms K2148.of_power_bases
