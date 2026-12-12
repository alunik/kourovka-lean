import Roman.Defs

/-! A two-sided recurrence bounds a conjugacy orbit by a finite block. -/

namespace Roman

variable {G : Type*} [Group G]

private theorem finite_support {x : G} (f : ℕ → G)
    (hx : x ∈ Subgroup.closure {z | ∃ n : ℕ, 0 < n ∧ f n = z}) :
    ∃ N : ℕ, ∀ H : Subgroup G, (∀ n : ℕ, 0 < n → n ≤ N → f n ∈ H) → x ∈ H := by
  induction hx using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨n, hn, rfl⟩ := hz
    exact ⟨n, fun _ h => h n hn le_rfl⟩
  | one => exact ⟨0, fun H _ => H.one_mem⟩
  | mul _ _ _ _ ix iy =>
    obtain ⟨N, hN⟩ := ix
    obtain ⟨M, hM⟩ := iy
    refine ⟨max N M, fun H h => H.mul_mem (hN H ?_) (hM H ?_)⟩
    · exact fun n hn hle => h n hn (hle.trans (le_max_left _ _))
    · exact fun n hn hle => h n hn (hle.trans (le_max_right _ _))
  | inv _ _ ix =>
    obtain ⟨N, hN⟩ := ix
    exact ⟨N, fun H h => H.inv_mem (hN H h)⟩

private theorem half_bound (a t : G)
    (hm : a ∈ Subgroup.closure {x | ∃ n : ℕ, 0 < n ∧ (t⁻¹)^n * a * ((t⁻¹)^n)⁻¹ = x}) :
    ∃ N : ℕ, ∀ H : Subgroup G, (∀ n : ℕ, n ≤ N → t^n * a * (t^n)⁻¹ ∈ H) →
      ∀ n : ℕ, t^n * a * (t^n)⁻¹ ∈ H := by
  obtain ⟨N, hN⟩ := finite_support (fun n => (t⁻¹)^n * a * ((t⁻¹)^n)⁻¹) hm
  refine ⟨N, fun H h n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ N
    · exact h n hn
    change a ∈ H.comap (MulAut.conj (t^n)).toMonoidHom
    apply hN
    intro k hk hkn
    change t^n * ((t⁻¹)^k * a * ((t⁻¹)^k)⁻¹) * (t^n)⁻¹ ∈ H
    have he : t^n * (t⁻¹)^k = t^(n-k) := by
      rw [inv_pow, ← pow_sub t (by omega : k ≤ n)]
    rw [show t^n * ((t⁻¹)^k * a * ((t⁻¹)^k)⁻¹) * (t^n)⁻¹ =
      (t^n * (t⁻¹)^k) * a * (t^n * (t⁻¹)^k)⁻¹ by group, he]
    exact ih (n-k) (by omega)

theorem orbit_fg (a t : G)
    (hp : a ∈ Subgroup.closure {x | ∃ n : ℕ, 0 < n ∧ t^n * a * (t^n)⁻¹ = x})
    (hm : a ∈ Subgroup.closure {x | ∃ n : ℕ, 0 < n ∧ (t⁻¹)^n * a * ((t⁻¹)^n)⁻¹ = x}) :
    (Subgroup.closure (Set.range fun i : ℤ => t^i * a * (t^i)⁻¹)).FG := by
  obtain ⟨N, hN⟩ := half_bound a t hm
  obtain ⟨M, hM⟩ := half_bound a t⁻¹ (by simpa only [inv_inv] using hp)
  let f (i : ℤ) := t^i * a * (t^i)⁻¹
  let J := Set.Icc (-(M : ℤ)) (N : ℤ)
  let H := Subgroup.closure (f '' J)
  have hp' : ∀ n : ℕ, t^n * a * (t^n)⁻¹ ∈ H := by
    apply hN H
    intro n hn
    apply Subgroup.subset_closure
    refine ⟨n, ?_, ?_⟩
    · change -(M : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ N
      omega
    · simp [f]
  have hm' : ∀ n : ℕ, (t⁻¹)^n * a * ((t⁻¹)^n)⁻¹ ∈ H := by
    apply hM H
    intro n hn
    apply Subgroup.subset_closure
    refine ⟨-(n : ℤ), ?_, ?_⟩
    · change -(M : ℤ) ≤ -(n : ℤ) ∧ -(n : ℤ) ≤ N
      omega
    · simp [f, zpow_neg, inv_pow]
  refine (Subgroup.fg_iff _).mpr ⟨f '' J, le_antisymm ?_ ?_, (Set.finite_Icc _ _).image f⟩
  · exact Subgroup.closure_mono (Set.image_subset_range _ _)
  · apply (Subgroup.closure_le H).mpr
    rintro _ ⟨i, rfl⟩
    change t^i * a * (t^i)⁻¹ ∈ H
    rcases le_total 0 i with hi | hi
    · simpa only [← zpow_natCast, Int.toNat_of_nonneg hi] using hp' i.toNat
    · have he : ((-i).toNat : ℤ) = -i := Int.toNat_of_nonneg (by omega)
      simpa only [← zpow_natCast, he, inv_zpow, zpow_neg, inv_inv] using hm' (-i).toNat

end Roman
