import Basic

set_option autoImplicit false

namespace Conrad

variable {A : Type} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]

/-- Disjointness is preserved under repeated addition in the first variable. -/
private theorem multiple_inf (a b : A) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : a ⊓ b = 0)
    (m : ℕ) : (m • a) ⊓ b = 0 := by
  induction m with
  | zero => rw [zero_smul, inf_eq_left.mpr hb]
  | succ m ih =>
    refine le_antisymm ?_ (le_inf (nsmul_nonneg ha _) hb)
    calc
      _ = (m • a + a) ⊓ b := by rw [succ_nsmul]
      _ ≤ ((m • a) ⊓ b) + (a ⊓ b) := by
        rw [inf_add, add_inf, add_inf]
        refine le_inf (le_inf inf_le_left ?_) (le_inf ?_ ?_)
        · exact inf_le_right.trans (le_add_of_nonneg_left (nsmul_nonneg ha m))
        · exact inf_le_right.trans (le_add_of_nonneg_right ha)
        · exact inf_le_right.trans (le_add_of_nonneg_right hb)
      _ = 0 := by rw [ih, hd, add_zero]

theorem multiples_inf (a b : A) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : a ⊓ b = 0)
    (m n : ℕ) : (m • a) ⊓ (n • b) = 0 := by
  rw [inf_comm]
  exact multiple_inf b (m • a) hb (nsmul_nonneg ha _) ((inf_comm _ _).trans
    (multiple_inf a b ha hb hd m)) n

theorem pos_mul_nat (x : A) (n : ℕ) : (n • x)⁺ = n • x⁺ := by
  have h := multiples_inf x⁺ x⁻ (posPart_nonneg _) (negPart_nonneg _)
    (posPart_inf_negPart_eq_zero _) n n
  rw [inf_eq_sub_posPart_sub, ← smul_sub, posPart_sub_negPart] at h
  exact (sub_eq_zero.mp h).symm

theorem abs_mul_nat (x : A) (n : ℕ) : |n • x| = n • |x| := by
  rw [← posPart_add_negPart, ← posPart_add_negPart x, smul_add, pos_mul_nat]
  congr 1
  change (-(n • x))⁺ = n • (-x)⁺
  rw [← smul_neg, pos_mul_nat]

/-- Order cancellation for positive natural multiples in a lattice-ordered group. -/
private theorem cancel_multiple {x y : A} {n : ℕ} (hn : 0 < n) (h : n • x ≤ n • y) :
    x ≤ y := by
  have h₁ : (x - y)⁺ ≤ n • (x - y)⁺ := by
    simpa only [one_smul] using nsmul_le_nsmul_left (posPart_nonneg (x - y)) (show 1 ≤ n from hn)
  rw [← pos_mul_nat, smul_sub, posPart_eq_zero.mpr (sub_nonpos.mpr h)] at h₁
  exact sub_nonpos.mp ((le_posPart _).trans h₁)

private theorem shift_bound (u x : A) : |(|u + x| - |u|)| ≤ |x| := by
  simpa only [add_sub_cancel_left] using abs_abs_sub_abs_le (u + x) u

private theorem mixed_bound (u x y : A) :
    |(|u + x + y| - (|u + x| + |u + y| - |u|))| ≤ 2 • |y| := by
  rw [show |u + x + y| - (|u + x| + |u + y| - |u|) =
      (|u + x + y| - |u + x|) + (|u| - |u + y|) by abel, two_nsmul]
  refine (abs_add_le _ _).trans (add_le_add (shift_bound (u + x) y) ?_)
  rw [abs_sub_comm]
  exact shift_bound u y

private theorem abs_multiple (a : A) (ha : 0 ≤ a) (s : ℤ) :
    ∃ m : ℕ, |s • a| = m • a := by
  obtain hs | hs := Int.natAbs_eq s
  · refine ⟨s.natAbs, ?_⟩
    conv_lhs => rw [hs, natCast_zsmul]
    exact abs_of_nonneg (nsmul_nonneg ha _)
  · refine ⟨s.natAbs, ?_⟩
    conv_lhs => rw [hs, neg_smul, abs_neg, natCast_zsmul]
    exact abs_of_nonneg (nsmul_nonneg ha _)

/-- The mixed difference of the absolute value vanishes in disjoint directions. -/
theorem rectangle (a b w : A) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : a ⊓ b = 0) (s t : ℤ) :
    |w + s • a + t • b| = |w + s • a| + |w + t • b| - |w| := by
  obtain ⟨m, hm⟩ := abs_multiple a ha s
  obtain ⟨n, hn⟩ := abs_multiple b hb t
  have h : |(|w + s • a + t • b| - (|w + s • a| + |w + t • b| - |w|))| ≤ 0 := by
    apply le_trans _ (multiples_inf a b ha hb hd (2*m) (2*n)).le
    rw [mul_smul, mul_smul, ← hm, ← hn]
    refine le_inf ?_ (mixed_bound w (s • a) (t • b))
    rw [add_right_comm w, add_comm |w + s • a| |w + t • b|]
    exact mixed_bound w (t • b) (s • a)
  exact sub_eq_zero.mp (le_antisymm ((le_abs_self _).trans h)
    (neg_nonpos.mp ((neg_le_abs _).trans h)))

/-- The Archimedean condition here rules out bounded positive multiples.
It does not require positive elements to be order units. -/
theorem quadratic (arch : ∀ x y : A, (∀ n : ℕ, n • x ≤ y) → x ≤ 0)
    (a w : A) (ha : 0 < a)
    (h : ∀ n : ℕ, |w + (n : ℤ) • a| + |w + (-(n : ℤ)) • a| - 2 • |w| =
      (n*n) • (|w + (1 : ℤ) • a| + |w + (-(1 : ℤ)) • a| - 2 • |w|)) : False := by
  let d := |w + (1 : ℤ) • a| + |w + (-(1 : ℤ)) • a| - 2 • |w|
  have hd : d ≤ 0 := by
    apply arch d (2 • a)
    intro n
    by_cases hn : n = 0
    · rw [hn, zero_smul]
      exact nsmul_nonneg ha.le _
    apply cancel_multiple (Nat.pos_of_ne_zero hn)
    have hp : |(n : ℤ) • a| = n • a := by
      rw [natCast_zsmul, abs_of_nonneg (nsmul_nonneg ha.le n)]
    have hm : |(-(n : ℤ)) • a| = n • a := by rw [neg_smul, abs_neg, hp]
    have hu := add_le_add (abs_add_le w ((n : ℤ) • a)) (abs_add_le w ((-(n : ℤ)) • a))
    rw [hp, hm] at hu
    calc
      n • (n • d) = |w + (n : ℤ) • a| + |w + (-(n : ℤ)) • a| - 2 • |w| := by
        rw [← mul_smul]
        exact (h n).symm
      _ ≤ n • (2 • a) := by
        apply sub_le_iff_le_add.mpr
        exact hu.trans_eq (by rw [two_nsmul, two_nsmul, smul_add]; abel)
  apply ha.not_ge
  apply arch a (2 • |w|)
  intro n
  have hu := sub_nonpos.mp ((h n).trans_le (nsmul_nonpos hd _))
  calc
    n • a ≤ n • a + n • a := le_add_of_nonneg_right (nsmul_nonneg ha.le n)
    _ = (w + (n : ℤ) • a) + -(w + (-(n : ℤ)) • a) := by
      rw [neg_smul, natCast_zsmul]
      abel
    _ ≤ |w + (n : ℤ) • a| + |w + (-(n : ℤ)) • a| :=
      add_le_add (le_abs_self _) (neg_le_abs _)
    _ ≤ 2 • |w| := hu

end Conrad
