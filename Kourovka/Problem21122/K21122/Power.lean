import K21122.Data

/-! The fourth power in a finite block detects the first nonzero bit. -/
set_option autoImplicit false

namespace K21122
namespace PowerAux

variable {n : ℕ}

lemma bit_cases (b : B) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma double_bit (b : B) : b + b = 0 := by
  rw [← two_mul, show (2 : B) = 0 from by decide, zero_mul]

lemma double_s (s : S n) : s + s = 0 := by
  ext u
  exact double_bit (s u)

lemma double_v (a : V n) : a + a = 0 := by
  ext u
  exact double_bit (a u)

lemma tr_zero (a : V n) : tr (0 : S n) a = a := by
  ext u
  simp [tr]

lemma fourth (x : E n) :
    op (op x x) (op x x) =
      (⟨0, 0, dot (op x x).a (op x x).b, 0, 0⟩ : E n) := by
  simp only [op, ite_true, tr_zero, double_v, double_bit, double_s, zero_add]

lemma pair_cancel (s : S n) (hs : s ≠ 0) (f : V n)
    (hf : ∀ u, f (u + s) = f u) : ∑ u, f u = 0 := by
  refine Finset.sum_involution (fun u _ => u + s) ?_ ?_ ?_ ?_
  · intro u _
    rw [hf, double_bit]
  · intro u _ _
    exact fun he => hs (add_left_cancel (he.trans (add_zero u).symm))
  · intro u _
    exact Finset.mem_univ _
  · intro u _
    rw [add_assoc, double_s, add_zero]

lemma dot_zero (x : E n) (hs : x.s ≠ 0) :
    dot (op x x).a (op x x).b = 0 := by
  apply pair_cancel x.s hs
  intro u
  by_cases hb : x.bit = 0
  · simp only [op, hb, ite_true, Pi.add_apply, tr, add_assoc, double_s, add_zero]
    rw [add_comm (x.a (u + x.s)), add_comm (x.b (u + x.s))]
  · simp only [op, ite_eq_right hb, Pi.add_apply, tr, add_assoc, double_s, add_zero]
    rw [add_comm (x.a (u + x.s)), add_comm (x.b (u + x.s)), mul_comm]

end PowerAux

open PowerAux

theorem op_four {n : ℕ} (x : E n) :
    op (op x x) (op x x) = unitE n ∨
      (x.s = 0 ∧ x.bit = 1 ∧ op (op x x) (op x x) = centralE n) := by
  rw [fourth]
  by_cases hs : x.s = 0
  · rcases bit_cases x.bit with hb | hb
    · left
      simp [unitE, op, hs, hb, tr_zero, double_v, dot]
    · rcases bit_cases (dot (op x x).a (op x x).b) with hd | hd
      · left
        rw [hd]
        rfl
      · right
        refine ⟨hs, hb, ?_⟩
        rw [hd]
        rfl
  · left
    rw [dot_zero x hs]
    rfl

theorem op_hit (n : ℕ) :
    op (op (hitE n) (hitE n)) (op (hitE n) (hitE n)) = centralE n := by
  rw [fourth]
  simp [op, hitE, centralE, tr_zero, dot]

end K21122
