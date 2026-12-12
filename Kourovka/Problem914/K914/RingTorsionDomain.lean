import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! An ideal of a commutative ring for which all elements of the form
`1 + x` have finite multiplicative order is a nil ideal. -/

set_option autoImplicit false

namespace K914

variable {S : Type*} [CommRing S]

/-- A root of unity in a domain of positive characteristic has order prime to
the characteristic, so that order is a unit in the domain. -/
private lemma order_is_unit [IsDomain S] {p : ℕ} [CharP S p]
    (hp : p.Prime) {u : S} (hu : IsOfFinOrder u) : IsUnit (orderOf u : S) := by
  have : Fact p.Prime := ⟨hp⟩
  apply (CharP.isUnit_natCast_iff hp).mpr
  rintro ⟨n, hn⟩
  have hnpos : 0 < n := Nat.pos_of_ne_zero fun he => by
    rw [he, mul_zero] at hn
    exact hu.orderOf_pos.ne' hn
  have hpow : u ^ n = 1 := by
    apply (ExpChar.pow_prime_pow_mul_eq_one_iff p 1 n u).mp
    rw [pow_one, ← hn, pow_orderOf_eq_one]
  have hle := orderOf_le_of_pow_eq_one hnpos hpow
  rw [hn] at hle
  exact (lt_mul_of_one_lt_left hnpos hp.one_lt).not_ge hle

/-- In a domain a nonzero element of such an ideal would give a vanishing
geometric sum. Reduction modulo the ideal puts the order in the ideal. -/
private lemma adjoint_ideal_domain [IsDomain S] (I : Ideal S)
    (hI : ∀ x ∈ I, IsOfFinOrder (1 + x)) {x : S} (hx : x ∈ I) : x = 0 := by
  by_contra hx0
  let m := orderOf (1 + x)
  have hm : 0 < m := (hI x hx).orderOf_pos
  have hsum : (∑ i ∈ Finset.range m, (1 + x) ^ i) = 0 := by
    have he := geom_sum_mul (1 + x) m
    rw [add_sub_cancel_left, show (1 + x) ^ m = 1 from pow_orderOf_eq_one _, sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right hx0
  have hmem : (m : S) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hs := congrArg (Ideal.Quotient.mk I) hsum
    simpa [map_sum, Ideal.Quotient.eq_zero_iff_mem.mpr hx] using hs
  rcases CharP.char_is_prime_or_zero S (ringChar S) with hp | hp
  · have htop := I.eq_top_of_isUnit_mem hmem (order_is_unit hp (hI x hx))
    obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (hI (-1) (by simp [htop]))
    rw [add_neg_cancel, zero_pow hk.ne'] at he
    exact zero_ne_one he
  · have : CharP S 0 := hp ▸ ringChar.charP S
    have : CharZero S := CharP.charP_to_charZero S
    obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (hI m hmem)
    have hnat : (1 + m) ^ k = 1 := by
      apply Nat.cast_injective (R := S)
      simpa using he
    exact (one_lt_pow₀ (Nat.lt_add_of_pos_right hm) hk.ne').ne' hnat

/-- A torsion adjoint group forces nilpotence element by element. -/
theorem nilpotent_of_adjoint_ideal (I : Ideal S)
    (hI : ∀ x ∈ I, IsOfFinOrder (1 + x)) {x : S} (hx : x ∈ I) :
    IsNilpotent x := by
  apply nilpotent_iff_mem_prime.mpr
  intro P hP
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  refine adjoint_ideal_domain (I.map (Ideal.Quotient.mk P)) ?_
    (Ideal.mem_map_of_mem _ hx)
  intro y hy
  obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
    Ideal.Quotient.mk_surjective).mp hy
  obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (hI z hz)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, ?_⟩
  simpa using congrArg (Ideal.Quotient.mk P) he

end K914
