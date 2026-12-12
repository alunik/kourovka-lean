import K2148.Quasi
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.Ring

namespace K2148

abbrev Cover := FreeGroup Bool × Multiplicative ℤ
def a₀ : Cover := (FreeGroup.of true, 1)
def b₀ : Cover := (FreeGroup.of false, 1)
def z₀ : Cover := (1, Multiplicative.ofAdd 1)

theorem cover_countable : Countable Cover := by
  have hf : Countable (FreeGroup Bool) := Function.Injective.countable
    (f := FreeGroup.toWord) FreeGroup.toWord_injective
  have hz : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  exact inferInstanceAs (Countable (FreeGroup Bool × Multiplicative ℤ))

theorem central (t : Cover) : Commute t z₀ := by
  unfold Commute SemiconjBy
  ext <;> simp [z₀, mul_comm]

theorem initial_charge {q : FreeGroup Bool → ℝ} {D : ℝ} (hq : HQ q D)
    (hab : q (FreeGroup.of true * FreeGroup.of false *
      (FreeGroup.of true)⁻¹ * (FreeGroup.of false)⁻¹) = 1) :
    ∃ Q : Cover → ℝ, HQ Q D ∧ Q z₀ = 1 ∧ Q (a₀*b₀*a₀⁻¹*b₀⁻¹) = 1 := by
  let Q := fun t : Cover => q t.1 + (t.2.toAdd : ℝ)
  refine ⟨Q, ⟨hq.nonneg, ?_, ?_⟩, ?_, ?_⟩
  · intro x y
    have h : Q (x*y) - Q x - Q y = q (x.1*y.1) - q x.1 - q y.1 := by
      simp only [Q, Prod.fst_mul, Prod.snd_mul, toAdd_mul, Int.cast_add]
      ring
    rw [h]
    exact hq.defect _ _
  · intro x j
    change q (x.1^j) + ((x.2 ^ j).toAdd : ℝ) = (j:ℝ)*(q x.1+(x.2.toAdd:ℝ))
    rw [hq.hom, Int.toAdd_zpow, Int.cast_mul]
    ring
  · simp [Q, z₀, hq.one]
  · simpa [Q, a₀, b₀] using hab

end K2148
