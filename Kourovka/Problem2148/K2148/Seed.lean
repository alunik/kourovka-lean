import K2148.Filling

namespace K2148

variable {E : Type} [Group E] {z a b : E} {A : Subgroup E → Prop}

theorem handles_repeated (n : ℕ) (a b : E) :
    handles (List.replicate n (a,b)) = (a*b*a⁻¹*b⁻¹)^n := by
  simp [handles, List.map_replicate]

theorem derived_after_first (a b z : E) (n : ℕ) (hn : 0 < n) :
    DerivedPower (adjoin ⊥ ((a*b*a⁻¹*b⁻¹)^n * z^(-(n:ℤ)))) z := by
  refine ⟨n, hn, List.replicate n (a,b), ?_⟩
  rw [handles_repeated]
  let M : Subgroup E := adjoin ⊥ ((a*b*a⁻¹*b⁻¹)^n * z^(-(n:ℤ)))
  let π := QuotientGroup.mk' M
  have h : π ((a*b*a⁻¹*b⁻¹)^n * z^(-(n:ℤ))) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (mem_adjoin _ _)
  simp only [zpow_neg, zpow_natCast, map_mul, map_inv, mul_inv_eq_one] at h
  exact (QuotientGroup.eq (s := M)).mp h

/-- Initialize the iteration with a positive power in the derived group. -/
theorem first_filling {q : E → ℝ} {D : ℝ} (hq : HQ q D) (hz : q z = 1)
    (hc : ∀ t, Commute t z) (hab : q (a*b*a⁻¹*b⁻¹) = 1)
    (hav : Available A ⊥ z (a*b*a⁻¹*b⁻¹)) :
    ∃ N : Subgroup E, N.Normal ∧ A N ∧ DerivedPower N z ∧ Estimate N z (D+1) := by
  let h := a*b*a⁻¹*b⁻¹
  have hbot : ∀ x y : E, x⁻¹*y ∈ (⊥ : Subgroup E) → q x = q y := by
    intro x y hxy
    rw [Subgroup.mem_bot, inv_mul_eq_one] at hxy
    rw [hxy]
  have hzero : ∀ n : ℕ, |q (h^n*z^(-(n:ℤ)))| ≤ 1/2 := by
    intro n
    rw [hq.add_of_commute ((hc (h^n)).zpow_right _), ← zpow_natCast,
      hq.hom, hq.hom, hz, show q h = 1 from hab, Int.cast_neg]
    simp
  obtain ⟨n, hn, hA, he⟩ :=
    hav.choose_depth hq hz hbot (show (0:ℝ) < 1 by exact one_pos) (fun n => -(n:ℤ)) hzero
  exact ⟨_, inferInstanceAs (adjoin ⊥ (h^n*z^(-(n:ℤ)))).Normal, hA, derived_after_first a b z n hn, he⟩

end K2148
