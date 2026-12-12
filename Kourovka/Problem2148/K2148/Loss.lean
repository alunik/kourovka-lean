import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

namespace K2148

theorem length_cost (k : List ℤ) (hk : ∀ a ∈ k, a ≠ 0) :
    (k.length : ℝ) ≤ (k.map fun a : ℤ => |(a : ℝ)|).sum := by
  induction k with
  | nil => simp
  | cons a l ih =>
    have ha := hk a (by simp)
    have h' : (1 : ℝ) ≤ |(a : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |a| by have := abs_pos.mpr ha; omega)
    have h := ih (fun x hx => hk x (by simp [hx]))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    linarith

/-- A weighted polygon bound gives an arbitrarily small increase in defect.
The proof includes the zero-handle case. -/
theorem small_loss {B n g m S D ε R : ℝ}
    (hD : 0 ≤ D) (hB : 0 ≤ B) (_hε : 0 < ε)
    (hn : 3*B < n) (hdeep : 2*B*D+B ≤ ε * (n-3*B))
    (hg : 0 ≤ g) (hm : m ≤ S)
    (hpoly : n*S ≤ B * (4*g+3*m))
    (hR : R ≤ (2*g+m)*D + S / 2) :
    R ≤ 2*g*(D+ε) := by
  have hS : (n-3*B)*S ≤ 4*B*g := by nlinarith [mul_le_mul_of_nonneg_left hm hB]
  have hcost : (n-3*B)*(S*(D+1/2)) ≤ (n-3*B)*(2*g*ε) := by
    calc
      _ = (n-3*B)*S*(D+1/2) := by ring
      _ ≤ 4*B*g*(D+1/2) := by gcongr
      _ = 2*g*(2*B*D+B) := by ring
      _ ≤ 2*g*(ε*(n-3*B)) := by gcongr
      _ = _ := by ring
  have h := le_of_mul_le_mul_left hcost (by linarith : 0 < n-3*B)
  nlinarith [mul_le_mul_of_nonneg_right hm hD]

theorem deep_enough (B D ε : ℝ) (hε : 0 < ε) (a : ℕ) :
    ∃ n : ℕ, a ≤ n ∧ 3*B < n ∧ 2*B*D+B ≤ ε*((n:ℝ)-3*B) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (a : ℝ) (max (3*B) ((2*B*D+B) / ε + 3*B)))
  have h := max_lt_iff.mp hn
  have h' := max_lt_iff.mp h.2
  refine ⟨n, ?_, h'.1, ?_⟩
  · exact_mod_cast h.1.le
  · rw [mul_comm ε, ← div_le_iff₀ hε]
    linarith [h'.2]

end K2148
