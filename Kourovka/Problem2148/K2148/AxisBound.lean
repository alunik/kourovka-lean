import K2148.AxisRegular

/-! The entire commensurator of a regular element lies near its orbit. -/
namespace K2148.Cay.AxisMetric

variable {G : Type} [Group G] {X : Cay G} {D L : ℕ} {t x : G}

/-- Move two endpoints a possibly large distance without losing the middle
of the chord, provided that both endpoints were sufficiently far away. -/
theorem move_ends (ht : X.Thin D) {z a b c d : G} {E : ℕ}
    (ha : E + 4*err D < X.d z a) (hb : E + 4*err D < X.d z b)
    (hc : X.d a c ≤ E) (hd : X.d b d ≤ E)
    (h : excess X z a b ≤ 3*err D) : excess X z c d ≤ 5*err D := by
  have h₁ := excess_eq X z a c
  have h₂ := excess_eq X z d b
  have h₃ := X.tri z d b
  rw [X.symm d b] at h₃
  rw [X.symm d b] at h₂
  have := product ht z a b c
  have := product ht z c b d
  omega

theorem conjugate_dist (X : Cay G) (g t x : G) {m n : ℤ} (h : g*t^m*g⁻¹ = t^n)
    (r : ℤ) : X.d (g*(t^(m*r)*x)) (t^(n*r)*x) = X.d (g*x) x := by
  have he : g * t^(m*r) = t^(n*r) * g := by
    rw [zpow_mul, zpow_mul, ← h, conj_zpow, inv_mul_cancel_right]
  rw [← mul_assoc, he, mul_assoc, X.left]

namespace Line

variable (h : Line X D L (fun i : ℤ => t^i * x)) (ht : X.Thin D)
include ht h

theorem infinite (i : ℤ) (hi : t^i = 1) : i = 0 := by
  rcases le_total 0 i with hle | hle
  · have hq := h.growth ht hle
    rw [hi, zpow_zero, X.self] at hq
    omega
  · have hq := h.growth ht hle
    rw [hi, zpow_zero, X.self] at hq
    omega

theorem near_orbit (g : G) (hg : g ∈ CommAxis t) :
    ∃ k : ℤ, X.d (g*x) (t^k*x) ≤ L + 9*err D := by
  obtain ⟨m,n,hm,hg⟩ : ∃ m n : ℤ, 0 < m ∧ g*t^m*g⁻¹ = t^n := by
    obtain ⟨m,n,hm,_,he⟩ := mem_CommAxis.mp hg
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · exact ⟨-m,-n,by omega,by rw [zpow_neg,zpow_neg,← he,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]⟩
    exact ⟨m,n,hgt,he⟩
  let E := X.d (g*x) x
  let r : ℤ := ↑(E + 4 * err D + 1)
  have hr : (E : ℤ) + 4 * (err D : ℤ) < m*r := by
    have hh := le_mul_of_one_le_left (show 0 ≤ r by unfold r; omega) (show 1 ≤ m by omega)
    unfold r at *
    omega
  have hi : m * (-r) ≤ 0 := by rw [mul_neg]; omega
  have hj : 0 ≤ m*r := by omega
  have h₁ := h.growth ht hi
  have h₂ := h.growth ht hj
  have h₃ := h.chord ht hi hj
  rw [zpow_zero, one_mul, X.symm] at h₁
  rw [zpow_zero, one_mul] at h₂ h₃
  have hm' : E + 4 * err D < X.d (g*x) (g*(t^(m*(-r))*x)) := by
    rw [X.left]
    rw [mul_neg] at h₁ ⊢
    omega
  have hn' : E + 4 * err D < X.d (g*x) (g*(t^(m*r)*x)) := by rw [X.left]; omega
  have h₄ := move_ends ht hm' hn' (conjugate_dist X g t x hg (-r)).le
    (conjugate_dist X g t x hg r).le (by rw [excess_left]; exact h₃)
  obtain ⟨k,hk⟩ := h.track ht h₄
  exact ⟨k,by omega⟩

theorem bounded (g : G) (hg : g ∈ CommAxis t) :
    ∃ i : ℤ, X.d (t^i) g ≤ L + 9*err D + 2*X.d 1 x := by
  obtain ⟨i,hi⟩ := h.near_orbit ht g hg
  have hx (y : G) : X.d y (y*x) = X.d 1 x := by simpa only [mul_one] using X.left y 1 x
  have h₁ := X.tri (t^i) (t^i*x) (g*x)
  have h₂ := X.tri (t^i) (g*x) g
  rw [hx, X.symm (t^i*x) (g*x)] at h₁
  rw [X.symm (g*x) g, hx g] at h₂
  exact ⟨i, by omega⟩

end Line

end K2148.Cay.AxisMetric
