import K131.Defs

noncomputable section
namespace K131.Mode

/-- At the distinguished weight, every retained factor is at least one
after scaling, and every further factor is at most one. We clear all
factorials and powers to work in the naturals. -/
private theorem below (x w d n : ℕ) (hd : d ≤ n) (hx : n * w ≤ x) :
    x ^ d * n.factorial * w ^ n ≤ x ^ n * d.factorial * w ^ d := by
  induction n, hd using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    have h := ih ((Nat.mul_le_mul_right w (Nat.le_succ n)).trans hx)
    rw [Nat.factorial_succ, pow_succ, pow_succ x]
    calc
      _ = (x ^ d * n.factorial * w ^ n) * ((n + 1) * w) := by ac_rfl
      _ ≤ (x ^ n * d.factorial * w ^ d) * x := Nat.mul_le_mul h hx
      _ = _ := by ac_rfl

private theorem above (x w n d : ℕ) (hd : n ≤ d) (hx : x ≤ (n+1) * w) :
    x ^ d * n.factorial * w ^ n ≤ x ^ n * d.factorial * w ^ d := by
  induction d, hd using Nat.le_induction with
  | base => exact le_rfl
  | succ d hd ih =>
    have h := hx.trans (Nat.mul_le_mul_right w (Nat.succ_le_succ hd))
    rw [Nat.factorial_succ, pow_succ, pow_succ w]
    calc
      _ = (x ^ d * n.factorial * w ^ n) * x := by ac_rfl
      _ ≤ (x ^ n * d.factorial * w ^ d) * ((d + 1) * w) := Nat.mul_le_mul ih h
      _ = _ := by ac_rfl

private theorem single (x w n d : ℕ) (hw : 0 < w) (hn : n = x / w) :
    x ^ d * n.factorial * w ^ n ≤ x ^ n * d.factorial * w ^ d := by
  subst n
  rcases le_total d (x/w) with h|h
  · exact below x w d _ h (Nat.div_mul_le_self x w)
  · exact above x w _ d h (le_of_lt ((Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)))

theorem compare_weights {T : Type} [Fintype T] (x c d : T → ℕ) (w : ℕ) (hw : 0 < w)
    (hc : ∀ t, c t = x t / w) (he : ∑ t, c t = ∑ t, d t) :
    (∏ t, x t ^ d t) * (∏ t, (c t).factorial) ≤
    (∏ t, x t ^ c t) * (∏ t, (d t).factorial) := by
  have h : (∏ t, x t ^ d t * (c t).factorial * w ^ c t) ≤
      ∏ t, x t ^ c t * (d t).factorial * w ^ d t :=
    Finset.prod_le_prod fun t _ => single (x t) w (c t) (d t) hw (hc t)
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, he] at h
  exact Nat.le_of_mul_le_mul_right h (pow_pos hw _)

theorem compare_cards {T : Type} [Fintype T] (x c d : T → ℕ) (w : ℕ) (hw : 0 < w)
    (hc : ∀ t, c t = x t / w) (he : ∑ t, c t = ∑ t, d t)
    {a b k : ℕ}
    (ha : a * (∏ t, (c t).factorial) = k * (∏ t, x t ^ c t))
    (hb : b * (∏ t, (d t).factorial) = k * (∏ t, x t ^ d t)) :
    b ≤ a := by
  have hp (f : T → ℕ) : 0 < ∏ t, (f t).factorial :=
    Finset.prod_pos fun _ _ => Nat.factorial_pos _
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (hp d) (hp c))
  calc
    b * ((∏ t, (d t).factorial) * (∏ t, (c t).factorial)) =
        k * ((∏ t, x t ^ d t) * (∏ t, (c t).factorial)) := by
      rw [← mul_assoc, hb, mul_assoc]
    _ ≤ k * ((∏ t, x t ^ c t) * (∏ t, (d t).factorial)) :=
      Nat.mul_le_mul_left _ (compare_weights x c d w hw hc he)
    _ = _ := by rw [← mul_assoc, ← ha]; ac_rfl

end K131.Mode
