import Mathlib

/-! The reciprocal scale, the two translation conditions, and Liman's subgroups. -/
set_option autoImplicit false

namespace K833
universe u

noncomputable def level (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

def Scaled {G : Type u} (f : G → ℝ) : Prop :=
  ∀ x, f x = 0 ∨ ∃ j : ℕ, f x = level j

def FiniteApprox {G : Type u} [Group G] (a : G) (f : G → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 0 < M ∧ ∀ k : ℕ,
    ∃ i : ℕ, i < M ∧ ∀ x : G, |f (x * a ^ k) - f (x * a ^ i)| < ε

def Returns {G : Type u} [Group G] (a : G) (f : G → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧ ∀ x : G, |f (x * a ^ d) - f x| < ε

variable {G : Type u} [Group G]

def stage (a b : G) (n : ℕ) : Subgroup G :=
  Subgroup.closure ({a ^ (n + 1), b} : Set G)

def meet (a b : G) : Subgroup G := ⨅ n : ℕ, stage a b n

theorem level_pos (j : ℕ) : 0 < level j := by
  unfold level
  positivity

theorem level_strict : StrictAnti level := by
  intro i j h
  unfold level
  apply one_div_lt_one_div_of_lt (by positivity)
  exact add_lt_add_left (Nat.cast_lt.mpr h) _

theorem level_small {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, level n < ε := by
  simpa [level] using exists_nat_one_div_lt hε

theorem approx_returns {a : G} {f : G → ℝ} (hf : FiniteApprox a f) :
    Returns a f := by
  intro ε hε
  obtain ⟨M, _, hM⟩ := hf ε hε
  obtain ⟨i, hi, h⟩ := hM M
  refine ⟨M - i, Nat.sub_pos_of_lt hi, fun x => ?_⟩
  specialize h (x * (a ^ i)⁻¹)
  rw [show a ^ M = a ^ i * a ^ (M - i) by rw [← pow_add, Nat.add_sub_of_le hi.le],
    ← mul_assoc, inv_mul_cancel_right] at h
  exact h

end K833
