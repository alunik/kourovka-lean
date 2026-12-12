import K131.Defs
namespace K131

theorem scale {n s m q r a R w : ℕ}
    (hn : 3 ≤ n) (hs : (3*q + (s+1))^2 ≤ n)
    (hr : r^(2*(s+1)) ≤ n) (ha : n ≤ a*r) (ha' : 1 < a)
    (hR : R ≤ r^(s+1)) (hw : a^s ≤ w) (hw' : w ≤ (s+1)*n^s)
    (hm : m*w ≤ n^(s+1)) (hm' : n^(s+1) ≤ (m+R)*w) :
    m ≤ n^2 ∧ ((m+1)^R)^q ≤ (n^(s+1))^m := by
  have hn' : 0 < n := by omega
  have hm2 : m ≤ n^2 := by
    have hr' : r^s ≤ n := by
      have : 0 < r := Nat.pos_of_ne_zero (by intro e; rw [e, mul_zero] at ha; omega)
      exact (Nat.pow_le_pow_right this (show s ≤ 2*(s+1) by omega)).trans hr
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < a) s)
    calc
      m*a^s ≤ m*w := Nat.mul_le_mul_left _ hw
      _ ≤ n^(s+1) := hm
      _ = n^s*n := pow_succ _ _
      _ ≤ (a*r)^s*n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _)
      _ = (a^s*r^s)*n := by rw [mul_pow]
      _ ≤ (a^s*n)*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr')
      _ = n^2*a^s := by ring
  have hlow : n ≤ (m+R)*(s+1) := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hn' s)
    calc
      n*n^s = n^(s+1) := by rw [pow_succ, mul_comm]
      _ ≤ (m+R)*w := hm'
      _ ≤ (m+R)*((s+1)*n^s) := Nat.mul_le_mul_left _ hw'
      _ = _ := by ring
  have hR2 : R^2 ≤ n := by
    have h := Nat.pow_le_pow_left hR 2
    rw [← pow_mul, mul_comm (s+1)] at h
    exact h.trans hr
  have hR3 : (3*q + (s+1))*R ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow, sq n]
    exact Nat.mul_le_mul hs hR2
  have he : 3*(R*q) ≤ (s+1)*m := by nlinarith
  refine ⟨hm2, ?_⟩
  have hup : m+1 ≤ n^3 := by nlinarith [Nat.mul_le_mul_right (n^2) hn]
  rw [← pow_mul, ← pow_mul]
  refine le_trans (Nat.pow_le_pow_left hup _) ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hn' he
end K131
