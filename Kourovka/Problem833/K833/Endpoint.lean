import K833.Attainment
import K833.Separation
import K833.Recurrence

/-! A scalar criterion for F. N. Liman's problem, Kourovka Notebook 8.33. -/

set_option autoImplicit false
namespace K833

section
universe v
variable {G : Type v} [Group G]

theorem approx_iff_returns {a : G} {f : G → ℝ} (hf : Scaled f) :
    FiniteApprox a f ↔ Returns a f :=
  ⟨approx_returns, returns_approx hf⟩

/-- Among all zero sets of normalized, b-invariant, uniformly recurrent functions
on the reciprocal scale, the intersection is the least one under inclusion. -/
theorem least_zero_set (a b : G) :
    IsLeast {Z : Set G | ∃ f : G → ℝ, Scaled f ∧ f 1 = 0 ∧
      (∀ x, f (x * b) = f x) ∧ Returns a f ∧ Z = {x | f x = 0}}
      (meet a b : Set G) := by
  constructor
  · obtain ⟨f, hf, hz, hb, ht⟩ := attain a b
    refine ⟨f, hf, (hz 1).mpr (Subgroup.one_mem _), hb, approx_returns ht, ?_⟩
    exact Set.ext fun x => (hz x).symm
  · rintro _ ⟨f, hf, h1, hb, hr, rfl⟩ x hx
    exact forced_zero hf h1 hb hr hx

theorem criterion (a b : G) :
    meet a b = Subgroup.zpowers b ↔
      ∃ f : G → ℝ, Scaled f ∧ (∀ x, f x = 0 ↔ x ∈ Subgroup.zpowers b) ∧
        (∀ x, f (x * b) = f x) ∧ FiniteApprox a f := by
  constructor
  · intro he
    obtain ⟨f, hf, hz, hb, ht⟩ := attain a b
    rw [he] at hz
    exact ⟨f, hf, hz, hb, ht⟩
  · rintro ⟨f, hf, hz, hb, ht⟩
    apply le_antisymm
    · intro z h
      exact (hz z).mp (forced_zero hf ((hz 1).mpr (Subgroup.one_mem _)) hb
        (approx_returns ht) h)
    · apply le_iInf
      intro n
      exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))

theorem return_criterion (a b : G) :
    meet a b = Subgroup.zpowers b ↔
      ∃ f : G → ℝ, Scaled f ∧ (∀ x, f x = 0 ↔ x ∈ Subgroup.zpowers b) ∧
        (∀ x, f (x * b) = f x) ∧ Returns a f := by
  rw [criterion]
  exact exists_congr fun f => and_congr_right fun hf =>
    and_congr_right fun _ => and_congr_right fun _ => approx_iff_returns hf

end

/-- The full answer, including the case of an infinite-order first generator.
All predicates in the public statement use only the standard library and Mathlib. -/
theorem kourovka_8_33.{u} :
    {G : Type u} → [Group G] → ∀ (a b : G),
      (⨅ n : ℕ, Subgroup.closure ({a ^ (n + 1), b} : Set G)) = Subgroup.zpowers b ↔
        ∃ f : G → ℝ,
          (∀ x, f x = 0 ∨ ∃ j : ℕ, f x = 1 / ((j : ℝ) + 1)) ∧
          (∀ x, f x = 0 ↔ x ∈ Subgroup.zpowers b) ∧
          (∀ x, f (x * b) = f x) ∧
          (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 0 < M ∧ ∀ k : ℕ,
            ∃ i : ℕ, i < M ∧ ∀ x : G, |f (x * a ^ k) - f (x * a ^ i)| < ε) := by
  intro G inst a b
  exact criterion a b

end K833
