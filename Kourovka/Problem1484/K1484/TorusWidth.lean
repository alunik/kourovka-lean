import K1484.TorusRing
import K1484.TorusOrder

namespace K1484.Quantum
open Weights

/-- The extreme term survives because only the extreme pair contributes. -/
theorem extreme (f g : R) (w : P →+ ℤ) {p q : P}
    (hp : p ∈ (coeff f).support) (hq : q ∈ (coeff g).support)
    (hf : ∀ i ∈ (coeff f).support, key w i ≤ key w p)
    (hg : ∀ j ∈ (coeff g).support, key w j ≤ key w q) :
    p + q ∈ (coeff (f * g)).support := by
  apply Finsupp.mem_support_iff.mpr
  change conv (coeff f) (coeff g) (p + q) ≠ 0
  simp only [conv, Finsupp.sum_apply]
  simp only [Finsupp.sum]
  rw [Finset.sum_eq_single_of_mem p hp]
  · rw [Finset.sum_eq_single_of_mem q hq]
    · rw [Finsupp.single_eq_same]
      exact mul_ne_zero (mul_ne_zero (Finsupp.mem_support_iff.mp hp)
        (Finsupp.mem_support_iff.mp hq)) (twist_ne p q)
    · intro j _ hj
      exact Finsupp.single_eq_of_ne (fun h => hj (add_left_cancel h.symm))
  · intro i hi hip
    apply Finset.sum_eq_zero
    intro j hj
    exact Finsupp.single_eq_of_ne (Weights.sum_ne (hf i hi) (hg j hj) hip)

/-- The product has a term of weight at least the sum of any two input weights. -/
theorem bound (w : P →+ ℤ) {f g : R} {i j : P}
    (hi : i ∈ (coeff f).support) (hj : j ∈ (coeff g).support) :
    ∃ k ∈ (coeff (f * g)).support, w i + w j ≤ w k := by
  obtain ⟨p,hp,hf⟩ := Finset.exists_max_image _ (key w) ⟨i,hi⟩
  obtain ⟨q,hq,hg⟩ := Finset.exists_max_image _ (key w) ⟨j,hj⟩
  refine ⟨p + q, extreme f g w hp hq hf hg, ?_⟩
  rw [map_add]
  exact add_le_add (le_of_key_le (hf i hi)) (le_of_key_le (hg j hj))

theorem has_term {f : R} (hf : f ≠ 0) : (coeff f).support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr hf

theorem weight_zero (w : P →+ ℤ) {f g : R}
    (h : ∀ k ∈ (coeff (f * g)).support, w k = 0) {i j : P}
    (hi : i ∈ (coeff f).support) (hj : j ∈ (coeff g).support) :
    w i + w j = 0 := by
  obtain ⟨p,hp,hu⟩ := bound w hi hj
  obtain ⟨q,hq,hl⟩ := bound (-w) hi hj
  simp only [AddMonoidHom.neg_apply, h q hq, neg_zero] at hl
  rw [h p hp] at hu
  omega

instance : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro f g he
    by_contra! hh
    obtain ⟨i,hi⟩ := has_term hh.1
    obtain ⟨j,hj⟩ := has_term hh.2
    obtain ⟨k,hk,_⟩ := bound 0 hi hj
    rw [he] at hk
    exact (Finsupp.mem_support_iff.mp hk) rfl

instance : IsDomain R := NoZeroDivisors.to_isDomain R

end K1484.Quantum
