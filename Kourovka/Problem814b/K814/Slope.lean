import K814.Strip

/-! # The linear coefficient of a level-preserving homomorphism -/

namespace K814

variable {G H : Type} [Group G] [Group H] {u : G → ℕ} {w : H → ℕ} {n : ℕ}
  {r : G → G → Prop} {s : H → H → Prop}

/-- The coefficient on an occupied level is the leading coordinate of the
image of a basis element. On an unused source level take coefficient one. -/
theorem slope (sr : ISeries r) (hu : Indexing r n u) (hw : Indexing s n w)
    (B : Chart u) (C : Chart w) (f : G →* H) (hf : ∀ z, w (f z) = u z) (i : ℕ) :
    ∃ a : ℚ, a ≠ 0 ∧ (¬ Active u i → a = 1) ∧
      ∀ x, u x ≤ i → (C.c (f x) i : ℚ) = a * (B.c x i : ℚ) := by
  by_cases hi : Active u i
  · obtain ⟨g, hg, hc⟩ := B.basis hi ((hu.zero 1).mpr rfl)
    have hfg : w (f g) = i := (hf g).trans hg
    have hne : f g ≠ 1 := fun e => hi.1 (hfg.symm.trans ((hw.zero _).mpr e))
    have ha : C.c (f g) i ≠ 0 := hfg ▸ C.lead _ hne
    refine ⟨C.c (f g) i, by exact_mod_cast ha, fun h => (h hi).elim, ?_⟩
    intro x hx
    let z := g ^ (-B.c x i) * x
    have hz : u z ≤ i :=
      hu.mul_le sr _ _ ((hu.pow_le sr g _).trans hg.le) hx
    have hz0 : B.c z i = 0 := by
      unfold z
      rw [B.sum _ _ _ (Or.inr hx), B.zcoord _ hg.le, hc, mul_one, neg_add_cancel]
    have hzi : u z < i := by
      refine lt_of_le_of_ne hz ?_
      intro e
      have hne' : z ≠ 1 := fun he => hi.1 (e.symm.trans ((hu.zero _).mpr he))
      exact B.lead _ hne' (e.symm ▸ hz0)
    have hfx : w (f x) ≤ i := (hf x).le.trans hx
    have hc0 := C.above (f z) i ((hf z).trans_lt hzi)
    unfold z at hc0
    rw [map_mul, map_zpow, C.sum _ _ _ (Or.inr hfx), C.zcoord _ hfg.le] at hc0
    have eqn : C.c (f x) i = C.c (f g) i * B.c x i := by linear_combination hc0
    exact_mod_cast eqn
  · refine ⟨1, one_ne_zero, fun _ => rfl, ?_⟩
    intro x hx
    by_cases h0 : i = 0
    · have e := (hu.zero x).mp (Nat.eq_zero_of_le_zero (h0 ▸ hx))
      simp [e, B.one, C.one]
    · have hlt : u x < i := lt_of_le_of_ne hx (fun e => hi ⟨h0, x, e⟩)
      rw [B.inactive x hi, C.above _ i ((hf x).trans_lt hlt)]
      simp

end K814
