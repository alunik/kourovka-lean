import K1745.Base

/-! The cyclic witness. The conjugating involution interchanges the all-ones
line on the first five coordinates and the last coordinate. -/
namespace K1745

namespace CyclicWitness

def shift (v : V) : V := ![v 1, v 2, v 3, v 4, v 0, 2 * v 5]

def back (v : V) : V := ![v 4, v 0, v 1, v 2, v 3, 12 * v 5]

/-- A five-cycle on the first five coordinates and multiplication by two on the sixth. -/
def a : G where
  toFun := shift
  invFun := back
  left_inv := by
    intro v
    funext i
    fin_cases i <;> try rfl
    change 12 * (2 * v 5) = v 5
    rw [← mul_assoc, show (12 : F) * 2 = 1 by decide, one_mul]
  right_inv := by
    intro v
    funext i
    fin_cases i <;> try rfl
    change 2 * (12 * v 5) = v 5
    rw [← mul_assoc, show (2 : F) * 12 = 1 by decide, one_mul]
  map_add' := by
    intro v w
    funext i
    fin_cases i <;> try rfl
    change 2 * (v 5 + w 5) = 2 * v 5 + 2 * w 5
    exact mul_add _ _ _
  map_smul' := by
    intro c v
    funext i
    fin_cases i <;> try rfl
    change 2 * (c * v 5) = c * (2 * v 5)
    exact mul_left_comm _ _ _

theorem a_monomial : Monomial a := by
  refine ⟨1, fun i => if i = 5 then 2 else 1, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro v i
    by_cases hi : i = 5
    · subst i
      rfl
    · simp only [hi, ite_false, one_mul]
      fin_cases i <;> first | rfl | exact (hi rfl).elim

/-- 14 is the inverse of 5 in the prime field. -/
def mean (v : V) : F := 14 * (v 0 + v 1 + v 2 + v 3 + v 4)

def swap (v : V) : V := fun i =>
  if i = 5 then mean v else v i - mean v + v 5

theorem mean_shift (v : V) : mean (shift v) = mean v := by
  change 14 * (v 1 + v 2 + v 3 + v 4 + v 0) = 14 * (v 0 + v 1 + v 2 + v 3 + v 4)
  ring

theorem mean_swap (v : V) : mean (swap v) = v 5 := by
  calc
    mean (swap v) = mean v + (14 * 5 : F) * (v 5 - mean v) := by
      simp [mean, swap]
      ring
    _ = v 5 := by rw [show (14 : F) * 5 = 1 by decide]; ring

theorem swap_twice (v : V) : swap (swap v) = v := by
  funext i
  change (if i = 5 then mean (swap v) else swap v i - mean (swap v) + swap v 5) = v i
  rw [mean_swap]
  by_cases hi : i = 5
  · simp [hi]
  · simp [swap, hi]

/-- The involution fixing the sum-zero subspace in the first five coordinates. -/
def g : G where
  toFun := swap
  invFun := swap
  left_inv := swap_twice
  right_inv := swap_twice
  map_add' := by
    intro v w
    funext i
    by_cases hi : i = 5 <;> simp [swap, mean, hi] <;> ring
  map_smul' := by
    intro c v
    funext i
    by_cases hi : i = 5 <;> simp [swap, mean, hi] <;> ring

theorem z_pres : Pres (g⁻¹ * a * g) := by
  intro v
  change mean (shift (swap v)) = 0 ↔ v 5 = 0
  rw [mean_shift, mean_swap]

theorem pow_conj (n : ℕ) : (g⁻¹ * a * g) ^ n = g⁻¹ * a ^ n * g := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, pow_succ]; group

def e : V := ![1, 0, 0, 0, 0, 0]

theorem z_fifth (v : V) : ((g⁻¹ * a * g) ^ 5 : G) v = swap ((a ^ 5 : G) (swap v)) := by
  rw [pow_conj]
  rfl

/-- The fifth power sends the first basis vector to a vector with nonzero second
coordinate. Any scalar multiple of that basis vector has zero second coordinate. -/
theorem fifth_ne : swap ((a ^ 5 : G) (swap e)) 1 ≠ 0 := by decide

theorem z_not_good : ¬ Good (g⁻¹ * a * g) := by
  rintro (h | ⟨c, hc⟩)
  · rw [pow_conj] at h
    have h' : a ^ 11 = 1 := by
      calc
        a ^ 11 = g * (g⁻¹ * a ^ 11 * g) * g⁻¹ := by group
        _ = 1 := by rw [h]; simp
    have hf := congrArg (fun y : G => y e 0) h'
    change (0 : F) = 1 at hf
    exact (by decide : (0 : F) ≠ 1) hf
  · have hf := congrFun (hc e rfl) 1
    rw [z_fifth, Pi.smul_apply, smul_eq_mul, show e 1 = 0 from rfl, mul_zero] at hf
    exact fifth_ne hf

end CyclicWitness

open CyclicWitness in
theorem witness : ∃ a g : G, Monomial a ∧ Pres (g⁻¹ * a * g) ∧ ¬ Good (g⁻¹ * a * g) :=
  ⟨a, g, a_monomial, z_pres, z_not_good⟩

end K1745
