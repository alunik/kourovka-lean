import K1618.SeqOrder

/-! Translation of the integer indices preserves both the product and the colex order. -/
noncomputable section
namespace K1618.Seq

variable {Q A B : Type} [Group Q] [AddCommGroup A] [AddCommGroup B]
  {S : Stage Q A} {D : Step S B}

private def translate (k : ℤ) (a : Seq D ℤ) : Seq D ℤ := ⟨SeqTools.slide k a.val⟩

private theorem translate_apply (k : ℤ) (a : Seq D ℤ) (i : ℤ) :
    (translate k a).val i = a.val (i-k) := rfl

private theorem tail_translate (k : ℤ) (a : Seq D ℤ) (i : ℤ) :
    tail D i (translate k a) = tail D (i-k) a := by
  apply S.coord.injective
  ext n
  rw [tail_apply, translate_apply, tail_apply]
  congr 2
  omega

/-- Positive translations shift layers towards larger indices. -/
def shift (D : Step S B) (k : ℤ) : MulAut (Seq D ℤ) where
  toFun := translate k
  invFun := translate (-k)
  left_inv a := by
    ext i
    simp only [translate_apply, sub_neg_eq_add, add_sub_cancel_right]
  right_inv a := by
    ext i
    simp only [translate_apply, sub_neg_eq_add, sub_add_cancel]
  map_mul' a b := by
    ext i
    rw [translate_apply, mul_apply, mul_apply, translate_apply, translate_apply, tail_translate]
    rw [show i + 1 - k = i - k + 1 by omega]

@[simp] theorem shift_apply (k : ℤ) (a : Seq D ℤ) (i : ℤ) :
    (shift D k a).val i = a.val (i-k) := rfl

theorem tail_shift (k : ℤ) (a : Seq D ℤ) (i : ℤ) :
    tail D i (shift D k a) = tail D (i-k) a := tail_translate _ _ _

theorem shift_strictMono [LinearOrder B] (D : Step S B) (k : ℤ) :
    StrictMono (shift D k) := by
  intro a b h
  exact SeqTools.slide_lt k (a := a.val) (b := b.val) h

@[simp] theorem shift_zero (D : Step S B) : shift D 0 = 1 := by
  ext a i
  change (shift D 0 a).val i = a.val i
  rw [shift_apply, sub_zero]

theorem shift_add (D : Step S B) (j k : ℤ) :
    shift D (j+k) = shift D j * shift D k := by
  ext a i
  change (shift D (j+k) a).val i = (shift D j (shift D k a)).val i
  rw [shift_apply, shift_apply, shift_apply, sub_add_eq_sub_sub]

theorem shift_pow (D : Step S B) (n : ℕ) :
    (shift D 1)^n = shift D (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, shift_add]

@[simp] theorem shift_single (D : Step S B) (k j : ℤ) (b : B) :
    shift D k (single D j b) = single D (j+k) b := by
  ext i
  rw [shift_apply, single_val, single_val, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : j+k = i
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

end K1618.Seq
