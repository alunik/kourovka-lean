import K1484.TorusRing
import K1484.Data

noncomputable section

namespace K1484.Quantum

/-- Monomial units. In this field all nonzero coefficients are signs. -/
def H : Subgroup Rˣ where
  carrier := {a | ∃ p x, a.val = term p x}
  one_mem' := ⟨0, 1, rfl⟩
  mul_mem' := by
    intro a b ha hb
    obtain ⟨p,x,hx⟩ := ha
    obtain ⟨q,y,hy⟩ := hb
    exact ⟨p + q, x * y * twist p q, by rw [Units.val_mul, hx, hy, term_mul]⟩
  inv_mem' := by
    intro a ha
    obtain ⟨p,x,hx⟩ := ha
    have xn : x ≠ 0 := by
      intro hx0
      apply a.ne_zero
      rw [hx, hx0]
      exact Finsupp.single_zero _
    let z := (x * twist p (-p))⁻¹
    have hz : a.val * term (-p) z = 1 := by
      rw [hx, term_mul, add_neg_cancel, mul_right_comm,
        mul_inv_cancel₀ (mul_ne_zero xn (twist_ne _ _)), one_term]
    refine ⟨-p,z,?_⟩
    calc
      (a⁻¹).val = (a⁻¹).val * 1 := (mul_one _).symm
      _ = (a⁻¹).val * (a.val * term (-p) z) := congrArg _ hz.symm
      _ = term (-p) z := by rw [← mul_assoc, Units.inv_mul, one_mul]

def e₁ : P := (1, 0)
def e₂ : P := (0, 1)

def X : H :=
  ⟨⟨term e₁ 1, term (-e₁) 1,
    by rw [term_mul, add_neg_cancel, one_term]; simp [twist, e₁],
    by rw [term_mul, neg_add_cancel, one_term]; simp [twist, e₁]⟩, e₁, 1, rfl⟩

def Y : H :=
  ⟨⟨term e₂ 1, term (-e₂) 1,
    by rw [term_mul, add_neg_cancel, one_term]; simp [twist, e₂],
    by rw [term_mul, neg_add_cancel, one_term]; simp [twist, e₂]⟩, e₂, 1, rfl⟩

theorem valX : valR X = term e₁ 1 := rfl
theorem valY : valR Y = term e₂ 1 := rfl

theorem anti : valR X * valR Y = -(valR Y * valR X) := by
  rw [valX, valY, term_mul, term_mul, add_comm e₂ e₁]
  simp [twist, e₁, e₂, term_neg]

theorem term_dich (p q : P) (x y : K) :
    term p x * term q y = term q y * term p x ∨
    term p x * term q y = -(term q y * term p x) := by
  rw [term_mul, term_mul, add_comm q p, mul_comm y x]
  rcases twist_sign p q with h | h <;> rcases twist_sign q p with g | g <;>
    simp [h, g, term_neg]

theorem mono (a : H) : ∃ p x, valR a = term p x := a.property

theorem dich (a b : H) :
    valR a * valR b = valR b * valR a ∨ valR a * valR b = -(valR b * valR a) := by
  obtain ⟨p,x,hx⟩ := mono a
  obtain ⟨q,y,hy⟩ := mono b
  rw [hx, hy]
  exact term_dich _ _ _ _

theorem central (a : H) (r : R) : valR a ^ 2 * r = r * valR a ^ 2 := by
  obtain ⟨p,x,hx⟩ := mono a
  rw [hx]
  induction r using induction with
  | hz => simp
  | ha a b ha hb => rw [mul_add, add_mul, ha, hb]
  | ht q y =>
    rcases term_dich p q x y with h | h
    · rw [pow_two, mul_assoc, h, ← mul_assoc, h, mul_assoc]
    · rw [pow_two, mul_assoc, h, mul_neg, ← mul_assoc, h, neg_mul, neg_neg, mul_assoc]

end K1484.Quantum
