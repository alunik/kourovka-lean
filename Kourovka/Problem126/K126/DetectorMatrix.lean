import K126.Base

/-! Adjacent entries and the last corner of an eight-by-eight unitriangular matrix. -/
set_option autoImplicit false
noncomputable section

namespace K126.Uni

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev M := Matrix (Fin 8) (Fin 8) k

def Strict (X : M) : Prop := ∀ i j, j ≤ i → X i j = 0

def Upper (B : M) : Prop := Strict (B - 1)

def adj (B : M) (i : Fin 7) := B i.castSucc i.succ

def corner (v : k) : M := Matrix.of fun i j => if i = 0 ∧ j = 7 then v else 0

lemma strict_prod {X Y : M} (hx : Strict X) (hy : Strict Y) (i j : Fin 8)
    (h : j.val ≤ i.val + 1) : (X * Y) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases e : a ≤ i
  · rw [hx i a e, zero_mul]
  · rw [hy a j (by omega), mul_zero]

lemma upper_one : Upper 1 := by
  intro i j _
  rw [sub_self, Matrix.zero_apply]

lemma upper_add {X : M} (h : Strict X) : Upper (1 + X) := by
  unfold Upper
  rw [add_sub_cancel_left]
  exact h

private lemma mul_step {B C : M} (hb : Upper B) (hc : Upper C) (i j : Fin 8)
    (h : j.val ≤ i.val + 1) :
    (B * C - 1) i j = (B - 1) i j + (C - 1) i j := by
  have e : B * C - 1 = (B - 1) * (C - 1) + (B - 1) + (C - 1) := by
    noncomm_ring
  rw [e, Matrix.add_apply, Matrix.add_apply, strict_prod hb hc i j h, zero_add]

lemma upper_mul {B C : M} (hb : Upper B) (hc : Upper C) : Upper (B * C) := by
  intro i j h
  rw [mul_step hb hc i j (by omega), hb i j h, hc i j h, zero_add]

lemma adj_mul {B C : M} (hb : Upper B) (hc : Upper C) (i : Fin 7) :
    adj (B * C) i = adj B i + adj C i := by
  have h := mul_step hb hc i.castSucc i.succ le_rfl
  simpa only [adj, Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt Fin.castSucc_lt_succ),
    sub_zero] using h

lemma upper_pow {B : M} (hb : Upper B) (n : ℕ) : Upper (B ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact upper_one
  | succ n ih => rw [pow_succ]; exact upper_mul ih hb

lemma pow_zero_below {X : M} (hx : Strict X) (m : ℕ) (i j : Fin 8)
    (h : j.val < i.val + m) : (X ^ m) i j = 0 := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply_ne (by omega : i ≠ j)]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases e : j ≤ a
    · rw [hx a j e, mul_zero]
    · rw [ih a (by omega), zero_mul]

lemma pow_step {X : M} (hx : Strict X) (i : Fin 7) :
    (X ^ (i.val + 1)) 0 i.succ = (X ^ i.val) 0 i.castSucc * adj X i := by
  rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i.castSucc]
  · rfl
  · intro b _ he
    have ec : i.castSucc.val = i.val := rfl
    have es : i.succ.val = i.val + 1 := rfl
    by_cases h : b < i.castSucc
    · rw [pow_zero_below hx i.val 0 b (by omega), zero_mul]
    · rw [hx b i.succ (by omega), mul_zero]
  · simp

lemma pow_seven {X : M} (hx : Strict X) :
    X ^ 7 = corner (∏ i, adj X i) := by
  ext i j
  by_cases e : i = 0 ∧ j = 7
  · obtain ⟨rfl, rfl⟩ := e
    simp only [corner, Matrix.of_apply, ite_true, and_self, Fin.prod_univ_succ,
      Fin.prod_univ_zero, mul_one]
    erw [pow_step hx 6, pow_step hx 5, pow_step hx 4, pow_step hx 3, pow_step hx 2,
      pow_step hx 1, pow_step hx 0]
    simp only [Fin.val_zero, pow_zero, mul_assoc]
    rw [show (1 : M) 0 (0 : Fin 7).castSucc = 1 from Matrix.one_apply_eq (0 : Fin 8), one_mul]
    rfl
  · rw [pow_zero_below hx 7 i j (by omega), corner, Matrix.of_apply, ite_eq_right e]

lemma upper_seven {B : M} (hb : Upper B) :
    B ^ 7 = 1 + corner (∏ i, adj B i) := by
  have h : (1 + (B - 1)) ^ 7 = 1 + corner (∏ i, adj (B - 1) i) := by
    rw [add_pow_char_of_commute 7 (Commute.one_left _), one_pow, pow_seven hb]
  simpa only [add_sub_cancel, adj, Matrix.sub_apply,
    Matrix.one_apply_ne (ne_of_lt Fin.castSucc_lt_succ), sub_zero] using h

lemma corner_zero : corner 0 = 0 := by
  ext i j
  simp [corner]

lemma corner_apply (v : k) : (1 + corner v : M) 0 7 = v := by
  simp [corner]

lemma corner_add (v w : k) :
    (1 + corner v) * (1 + corner w) = 1 + corner (v + w) := by
  have h : corner v * corner w = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro b _
    by_cases e : b = 7
    · simp [corner, e]
    · simp [corner, e]
  have hadd : corner (v + w) = corner v + corner w := by
    ext i j
    simp only [corner, Matrix.of_apply, Matrix.add_apply]
    split <;> simp
  rw [add_mul, one_mul, mul_add, mul_one, h, add_zero, hadd]
  abel

lemma upper_49 {B : M} (hb : Upper B) : B ^ 49 = 1 := by
  rw [show (49 : ℕ) = 7 * 7 from rfl, pow_mul, upper_seven (upper_pow hb 7)]
  have h : (∏ i, adj (B ^ 7) i) = 0 := by
    apply Finset.prod_eq_zero (i := 0) (Finset.mem_univ _)
    rw [upper_seven hb]
    simp [adj, corner]
  rw [h, corner_zero, add_zero]

lemma upper_inv {B : Mˣ} (hb : Upper B.val) : Upper (B⁻¹).val := by
  have e : B⁻¹ = B ^ 48 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ']
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact upper_49 hb
  rw [e, Units.val_pow_eq_pow_val]
  exact upper_pow hb _

def step (f : Fin 7 → k) : M := Matrix.of fun i j =>
  if h : i.val < 7 then if j.val = i.val + 1 then f ⟨i.val,h⟩ else 0 else 0

lemma strict_step (f : Fin 7 → k) : Strict (step f) := by
  intro i j h
  simp [step, show j.val ≠ i.val + 1 by omega]

def liftUnit (f : Fin 7 → k) : Mˣ :=
  let B := 1 + step f
  let hb : Upper B := upper_add (strict_step f)
  ⟨B, B ^ 48, (pow_succ' B 48).symm.trans (upper_49 hb),
    (pow_succ B 48).symm.trans (upper_49 hb)⟩

lemma liftUnit_upper (f : Fin 7 → k) : Upper (liftUnit f).val :=
  upper_add (strict_step f)

lemma liftUnit_adj (f : Fin 7 → k) (i : Fin 7) : adj (liftUnit f).val i = f i := by
  change (1 + step f : M) i.castSucc i.succ = f i
  rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt Fin.castSucc_lt_succ), zero_add]
  simp [step, i.isLt]

end K126.Uni
