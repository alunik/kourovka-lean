import Mathlib

/-! Replace finite real coordinates by integers while preserving all pairwise
comparisons and all equalities of differences. -/
set_option autoImplicit false
noncomputable section
namespace K1252.Approx
open Filter Topology Module Set

/-- Approximate simultaneously by rational-linear maps. The index set of the
Hamel basis may be infinite, but evaluation uses a finite sum. -/
theorem linear_approx :
    ∃ F : ℕ → ℝ →ₗ[ℚ] ℚ, ∀ x : ℝ, Tendsto (fun k => ((F k x : ℚ) : ℝ)) atTop (𝓝 x) := by
  classical
  let b := Basis.ofVectorSpace ℚ ℝ
  have approx (x : ℝ) : ∃ r : ℕ → ℚ, Tendsto (fun k => (r k : ℝ)) atTop (𝓝 x) := by
    obtain ⟨f, hf, ht⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
    choose g hg using (show ∀ n, ∃ q : ℚ, (q : ℝ) = f n from hf)
    exact ⟨g, by simpa only [hg] using ht⟩
  choose q hq using approx
  refine ⟨fun k => b.constr ℚ (fun i => q (b i) k), ?_⟩
  intro x
  have he : (∑ i ∈ (b.repr x).support, (b.repr x) i • b i) = x :=
    b.linearCombination_repr x
  rw [← he]
  simp only [map_sum, map_smul, Basis.constr_basis, Rat.cast_sum, smul_eq_mul, Rat.cast_mul]
  apply tendsto_finsetSum
  intro i _
  have halg (r : ℚ) : algebraMap ℚ ℝ r = (r : ℝ) := by
    simp
  simpa only [Algebra.smul_def, halg] using
    (hq (b i)).const_mul ((b.repr x i : ℚ) : ℝ)

variable {V : Type} [Finite V]

theorem clear_denoms (q : V → ℚ) :
    ∃ (D : ℚ) (z : V → ℤ), 0 < D ∧ ∀ i, (z i : ℚ) = D * q i := by
  classical
  let _ := Fintype.ofFinite V
  let d := ∏ i, (q i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => Rat.den_pos _
  have aux (i : V) : ∃ z : ℤ, (z : ℚ) = (d : ℚ) * q i := by
    obtain ⟨n, hn⟩ := (show (q i).den ∣ d from
      Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i))
    refine ⟨(n : ℤ) * (q i).num, ?_⟩
    have he : ((q i).num : ℚ) = q i * (q i).den :=
      (div_eq_iff (by exact_mod_cast (Rat.den_pos (q i)).ne')).mp (Rat.num_div_den (q i))
    rw [hn, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, he]
    ring
  choose z hz using aux
  exact ⟨d, z, by exact_mod_cast hd, hz⟩

/-- The sample can include repetitions. -/
theorem integerize (x : V → ℝ) :
    ∃ z : V → ℤ, (∀ i j, x i < x j → z i < z j) ∧
      (∀ i j, x i = x j → z i = z j) ∧
      ∀ i j u v, x i - x j = x u - x v → z i - z j = z u - z v := by
  obtain ⟨F, hF⟩ := linear_approx
  have hp : ∀ᶠ k in atTop, ∀ i j, x i < x j → F k (x i) < F k (x j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : x i < x j
    · filter_upwards [(hF (x i)).eventually_lt (hF (x j)) h] with k hk _
      exact_mod_cast hk
    · exact Eventually.of_forall fun _ he => (h he).elim
  obtain ⟨k, hk⟩ := hp.exists
  obtain ⟨D, z, hD, hz⟩ := clear_denoms (fun i => F k (x i))
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i j he
    have lt : (z i : ℚ) < z j := by
      rw [hz, hz]
      exact mul_lt_mul_of_pos_left (hk _ _ he) hD
    exact_mod_cast lt
  · intro i j he
    apply Int.cast_injective (α := ℚ)
    rw [hz, hz, he]
  · intro i j u v he
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sub, Int.cast_sub, hz, hz, hz, hz, ← mul_sub, ← mul_sub, ← map_sub,
      ← map_sub, he]

#print axioms integerize
end K1252.Approx

