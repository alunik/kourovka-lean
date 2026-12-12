import Mathlib

/-! Twisted Laurent polynomials in two variables over the field of three elements. -/
noncomputable section

namespace K1484.Quantum

abbrev P := ℤ × ℤ
abbrev K := ZMod 3
abbrev V := P →₀ K

/-- The sign for moving the second power of the first monomial across
the first power of the second monomial. -/
def twist (p q : P) : K := (-1 : K) ^ (p.2 * q.1)

theorem twist_sign (p q : P) : twist p q = 1 ∨ twist p q = -1 := by
  unfold twist
  rw [neg_one_zpow_eq_ite]
  split <;> simp

theorem twist_ne (p q : P) : twist p q ≠ 0 := by
  rcases twist_sign p q with h | h <;> simp [h]

theorem twist_cocycle (p q r : P) :
    twist p q * twist (p + q) r = twist q r * twist p (q + r) := by
  unfold twist
  rw [← zpow_add₀ (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)),
      ← zpow_add₀ (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0))]
  congr 1
  simp only [Prod.snd_add, Prod.fst_add]
  ring

/-- A distinct type so its product is the twisted convolution. -/
def R := V

instance : AddCommGroup R := inferInstanceAs (AddCommGroup V)
instance : Nontrivial R := inferInstanceAs (Nontrivial V)

def coeff (f : R) : V := f
def term (p : P) (x : K) : R := Finsupp.single p x

theorem term_neg (p : P) (x : K) : term p (-x) = -term p x :=
  Finsupp.single_neg _ _

theorem induction {C : R → Prop} (f : R)
    (hz : C 0) (ha : ∀ a b : R, C a → C b → C (a + b))
    (ht : ∀ p x, C (term p x)) : C f :=
  Finsupp.induction_linear (motive := C) f hz ha ht

def conv (f g : V) : V :=
  f.sum fun p x => g.sum fun q y => Finsupp.single (p + q) (x * y * twist p q)

theorem conv_add_left (f g h : V) : conv (f + g) h = conv f h + conv g h := by
  unfold conv
  apply Finsupp.sum_add_index'
  · intro p
    simp
  · intro p x y
    simp only [add_mul, Finsupp.single_add, Finsupp.sum_add]

theorem conv_add_right (f g h : V) : conv f (g + h) = conv f g + conv f h := by
  have add (p : P) (x : K) :
      (g + h).sum (fun q y => Finsupp.single (p + q) (x * y * twist p q)) =
      g.sum (fun q y => Finsupp.single (p + q) (x * y * twist p q)) +
      h.sum (fun q y => Finsupp.single (p + q) (x * y * twist p q)) := by
    apply Finsupp.sum_add_index'
    · simp
    · simp [mul_add, add_mul, Finsupp.single_add]
  simp only [conv, add, Finsupp.sum_add]

instance : NonUnitalNonAssocRing R where
  mul := conv
  zero_mul := by intro f; change conv 0 (coeff f) = 0; simp [conv]
  mul_zero := by intro f; change conv (coeff f) 0 = 0; simp [conv]
  left_distrib := conv_add_right
  right_distrib := conv_add_left

theorem term_mul (p q : P) (x y : K) :
    term p x * term q y = term (p + q) (x * y * twist p q) := by
  change conv (Finsupp.single p x) (Finsupp.single q y) = _
  unfold conv
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  rfl

instance : One R := ⟨term 0 1⟩
theorem one_term : (1 : R) = term 0 1 := rfl

theorem term_assoc (p q r : P) (x y z : K) :
    term p x * term q y * term r z = term p x * (term q y * term r z) := by
  simp only [term_mul, add_assoc]
  congr 1
  linear_combination x * y * z * twist_cocycle p q r

theorem conv_assoc (a b c : R) : a * b * c = a * (b * c) := by
  induction a using induction with
  | hz => simp
  | ha a b ha hb => simp only [add_mul, ha, hb]
  | ht p x =>
    induction b using induction with
    | hz => simp
    | ha a b ha hb => simp only [mul_add, add_mul, ha, hb]
    | ht q y =>
      induction c using induction with
      | hz => simp
      | ha a b ha hb => simp only [mul_add, ha, hb]
      | ht r z => exact term_assoc _ _ _ _ _ _

instance : Ring R where
  mul_assoc := conv_assoc
  one_mul := by
    intro a
    induction a using induction with
    | hz => simp
    | ha a b ha hb => rw [mul_add, ha, hb]
    | ht p x => rw [one_term, term_mul]; simp [twist]
  mul_one := by
    intro a
    induction a using induction with
    | hz => simp
    | ha a b ha hb => rw [add_mul, ha, hb]
    | ht p x => rw [one_term, term_mul]; simp [twist]

instance : CharP R 3 := by
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).2
  rw [← mul_one ((↑(3 : ℕ)) : R), ← nsmul_eq_mul, one_term]
  change (3 : ℕ) • (Finsupp.single 0 (1 : K) : V) = 0
  rw [Finsupp.smul_single, nsmul_eq_mul, mul_one, ZMod.natCast_self, Finsupp.single_zero]

end K1484.Quantum
