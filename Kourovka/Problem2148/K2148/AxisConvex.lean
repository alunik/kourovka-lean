import K2148.AxisBound

/-! Uniform quasiconvexity of all cosets of the commensurator. -/
namespace K2148.Cay.AxisMetric

variable {G : Type} [Group G] {X : Cay G} {D L : ℕ} {t x : G}

private theorem excess_near {a b z c d : G} (h : X.Between a b z) {r : ℕ}
    (ha : X.d a c ≤ r) (hb : X.d b d ≤ r) :
    excess X z c d ≤ 4 * r := by
  have h₁ := X.tri z a c
  have h₂ := X.tri z b d
  have h₃ := X.tri a c b
  have h₄ := X.tri c d b
  rw [X.symm z a] at h₁
  rw [X.symm d b] at h₄
  have := excess_eq X z c d
  unfold Between at h
  omega

namespace Line
variable (h : Line X D L (fun i : ℤ => t^i * x)) (ht : X.Thin D)
include ht h

private theorem near_member (g : G) (hg : g ∈ CommAxis t) :
    ∃ i : ℤ, X.d g (t^i*x) ≤ L + 9*err D + X.d 1 x := by
  obtain ⟨i,hi⟩ := h.near_orbit ht g hg
  have hh := X.tri g (g*x) (t^i*x)
  have hx : X.d g (g*x) = X.d 1 x := by simpa only [mul_one] using X.left g 1 x
  exact ⟨i, by omega⟩

theorem convex : ∃ R : ℕ, X.Convex (CommAxis t) R := by
  refine ⟨4*(L + 9*err D + X.d 1 x) + L + 4*err D + X.d 1 x, ?_⟩
  intro U a b z ha hb hz
  have hmem : a⁻¹*b ∈ CommAxis t := QuotientGroup.eq.mp (ha.trans hb.symm)
  have hseg : X.Between 1 (a⁻¹*b) (a⁻¹*z) := by
    have hl : X.Between (a⁻¹*a) (a⁻¹*b) (a⁻¹*z) := by
      unfold Between
      rw [X.left,X.left,X.left]
      exact hz
    simpa only [inv_mul_cancel] using hl
  obtain ⟨i,hi⟩ := h.near_member ht 1 (CommAxis t).one_mem
  obtain ⟨j,hj⟩ := h.near_member ht (a⁻¹*b) hmem
  obtain ⟨k,hk⟩ := h.track ht (excess_near hseg hi hj)
  have htmem : t ∈ CommAxis t := mem_CommAxis_of_commute (Commute.refl _)
  have hu : At U (a*t^k) := by
    have he : (QuotientGroup.mk a : G ⧸ CommAxis t) = QuotientGroup.mk (a*t^k) := by
      apply QuotientGroup.eq.mpr
      rw [inv_mul_cancel_left]
      exact (CommAxis t).zpow_mem htmem k
    exact he.symm.trans ha
  have h₁ := X.tri (a⁻¹*z) (t^k*x) (t^k)
  have h₂ : X.d (t^k*x) (t^k) = X.d 1 x := by
    rw [X.symm]
    simpa only [mul_one] using X.left (t^k) 1 x
  have h₃ : X.d (a⁻¹*z) (t^k) = X.d z (a*t^k) := by
    rw [← X.left a (a⁻¹*z) (t^k), mul_inv_cancel_left]
  have := X.dist_le z hu
  omega

end Line

end K2148.Cay.AxisMetric
