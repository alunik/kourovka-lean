import K228.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Order.Group.Subgroup

namespace K228
universe u

variable {G : Type u} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

/-- An ordered quotient by a convex normal subgroup. The section only defines
the order. Convexity implies monotonicity and hence independence of section. -/
theorem convQuotient (D : Subgroup G) [D.Normal] (hD : Conv D) :
    ∃ (Q : Type u) (_ : Group Q) (_ : LinearOrder Q) (_ : MulLeftMono Q) (_ : MulRightMono Q)
      (π : G →* Q), Function.Surjective π ∧ Monotone π ∧ ∀ x, π x = 1 ↔ x ∈ D := by
  classical
  let π := QuotientGroup.mk' D
  have sur : Function.Surjective π := QuotientGroup.mk'_surjective D
  have ker (x : G) : π x = 1 ↔ x ∈ D := QuotientGroup.eq_one_iff x
  let s := Function.surjInv sur
  have sec (q : G ⧸ D) : π (s q) = q := Function.surjInv_eq sur q
  let _ : LinearOrder (G ⧸ D) := LinearOrder.lift' s (Function.injective_surjInv sur)
  have fibre {a b c : G} (hab : a ≤ b) (hbc : b ≤ c) (hac : π a = π c) :
      π a = π b := by
    have hc : a⁻¹ * c ∈ D := by
      rw [← ker, map_mul, map_inv, hac, inv_mul_cancel]
    have hb : a⁻¹ * b ∈ D := hD.out D.one_mem hc
      ⟨by simpa using mul_le_mul_right hab a⁻¹, mul_le_mul_right hbc a⁻¹⟩
    rwa [← ker, map_mul, map_inv, inv_mul_eq_one] at hb
  have mono : Monotone π := by
    intro a b hab
    by_contra h
    have rev : s (π b) ≤ s (π a) := le_of_not_ge h
    apply h
    apply le_of_eq
    rcases le_total a (s (π b)) with hl | hr
    · exact (fibre hl rev (sec _).symm).trans (sec _)
    · exact (fibre hr hab (sec _)).symm.trans (sec _)
  have ml : MulLeftMono (G ⧸ D) := by
    constructor
    intro c a b hab
    have he := mono (mul_le_mul_right (show s a ≤ s b from hab) (s c))
    simpa only [map_mul, sec] using he
  have mr : MulRightMono (G ⧸ D) := by
    constructor
    intro c a b hab
    have he := mono (mul_le_mul_left (show s a ≤ s b from hab) (s c))
    simpa only [map_mul, sec] using he
  exact ⟨G ⧸ D, inferInstance, inferInstance, ml, mr, π, sur, mono, ker⟩

end K228
