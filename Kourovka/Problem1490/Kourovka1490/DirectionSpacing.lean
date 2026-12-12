import Kourovka1490.CountTracked

/-!
# Spacing before the final double

Every layer of depth greater than r-p and at most r/2 has the last two
doubles in its centralizing tail. If r is too small there are too many
such layers for the available class count.
-/

namespace Kourovka1490.Direction

open Kourovka1489

universe u

variable (G : Type u) [Group G] [Finite G] {p r K m a : ℕ}

theorem spacing (hp : p.Prime) (hg : IsPGroup p G)
    (hk : Nat.card (ConjClasses («prefix» G r)) ≤ K*p^3)
    (hK : 8*K+2 < p) (hr : p < r)
    (hfirst : width G p 0 = 2)
    (hs : ∀ i, 1 ≤ i → i < p-1 → width G p i = 1)
    (hd : width G p (p-1) = 2)
    (ht : ∀ i, p ≤ i → i < r-1 → width G p i = 1)
    (hrd : width G p (r-1) = 2) : r < 3*(r-p) := by
  by_contra! hsmall
  have hL := Count.second_level G hp.two_le hr hfirst hs hd ht hrd
  have hc : (r/2-(r-p))*(p-1)*p^2 ≤ Nat.card (ConjClasses («prefix» G r)) := by
    apply Count.prefix_interval G hp hg (l := r-p) (b := r/2) (by omega)
    intro i hi hib
    refine ⟨r-i-1,by omega,by omega,hs i (by omega) (by omega),?_,?_⟩
    · exact (Power.gamma_comm G i (r-i-1)).trans
        (Subgroup.lowerCentralSeries_antitone _ (by omega))
    · rw [Count.single_level G hfirst hs (i+1) (by omega) (by omega),
        Count.single_level G hfirst hs (r-i-1) (by omega) (by omega), hL]
      omega
  have hn : (r/2-(r-p))*(p-1) ≤ K*p := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos 2)
    rw [mul_assoc K p, ← pow_succ']
    exact hc.trans hk
  have hu : K*p ≤ 2*K*(p-1) := by
    rw [mul_comm 2 K,mul_assoc]
    exact Nat.mul_le_mul_left K (by omega)
  have h := Nat.le_of_mul_le_mul_right (hn.trans hu) (show 0 < p-1 by omega)
  omega

/-- The final term in the prefix is a central subgroup of order p². -/
theorem final_double (hp : p.Prime) (hg : IsPGroup p G)
    (hr : 0 < r) (hw : width G p (r-1) = 2) :
    gamma («prefix» G r) (r-1) ≤ Subgroup.center («prefix» G r) ∧
      Nat.card (gamma («prefix» G r) (r-1)) = p^2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have he : gamma («prefix» G (t+1)) t = layer G t :=
    (JZSection.quotient_gamma (gamma G (t+1)) t).symm
  change width G p t = 2 at hw
  change gamma («prefix» G (t+1)) t ≤ Subgroup.center («prefix» G (t+1)) ∧
    Nat.card (gamma («prefix» G (t+1)) t) = p^2
  rw [he,layer_card G hp hg,hw]
  exact ⟨layer_central G t,rfl⟩

theorem cutoff (hpoly : 25*(6*a+8)^2 < p) : 8*(55+a+1)+2 < p := by
  have h : 8*(6*a+8) ≤ (6*a+8)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- The numerical prerequisites of the short-power argument follow
from the same prime cutoffs as the tracked-position estimate. -/
theorem short_data (hp : p.Prime) (hg : Nat.card G = p^m)
    (hk : Nat.card (ConjClasses G) = Hall.count p m a)
    (hlarge : 2*3+6*a+4+4*kernelBudget 3 < p) (hpoly : 25*(6*a+8)^2 < p)
    (hr : p < r) (hc : r ≤ Group.nilpotencyClass G)
    (hfirst : width G p 0 = 2)
    (hs : ∀ i, 1 ≤ i → i < p-1 → width G p i = 1)
    (hd : width G p (p-1) = 2)
    (ht : ∀ i, p ≤ i → i < r-1 → width G p i = 1)
    (hrd : 2 ≤ width G p (r-1)) :
    p+4 ≤ r ∧ r < 3*(r-p) ∧ width G p (r-1) = 2 ∧
    Nat.card (ConjClasses («prefix» G r)) ≤ (55+a+1)*p^3 ∧ 55+a+1+6 < p := by
  have hK := cutoff hpoly
  obtain ⟨gap,hw,hcount⟩ := Count.second_position G hp hg hk hlarge hpoly
    (j := p) (by omega) hr hc hfirst hs hd.ge ht hrd
  exact ⟨gap,spacing G hp (IsPGroup.of_card hg) hcount hK hr hfirst hs hd ht hw,
    hw,hcount,by omega⟩

end Kourovka1490.Direction
