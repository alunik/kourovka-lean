import Kourovka1489.PowerGroup

/-!
The centralizer estimate in the proof of Jaikin-Zapirain's Theorem 1.2.
On an elementary abelian normal subgroup K, conjugation by x has order
dividing the index of K ∩ C_G(x) in C_G(x). This index serves as the
nilpotence bound for the difference operator.
-/

namespace Kourovka1489.JZCentralizer

open scoped IsMulCommutative

universe u

variable {p s : ℕ}

/-- On a group of exponent dividing p, all intermediate binomial terms vanish. -/
theorem end_pow {A : Type u} [AddCommGroup A] (hp : p.Prime)
    (he : ∀ v : A, p • v = 0) (X : AddMonoid.End A) (k : ℕ) :
    (1 + X) ^ (p ^ k) = 1 + X ^ (p ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_one, pow_one]
  | succ k ih =>
    rw [pow_succ p k, pow_mul, ih, pow_mul X]
    have h : (1 + X ^ (p ^ k)) ^ p - 1 = (X ^ (p ^ k)) ^ p := by
      apply AddMonoid.End.ext
      intro v
      obtain ⟨w, _, hw⟩ := Power.binomial_action hp (X ^ (p ^ k)) ⊤ (by simp) v (by simp)
      simpa only [he, map_zero, zero_add] using hw
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- Kernel growth gives the fixed-point estimate without choosing a Jordan basis. -/
theorem fixed_point_estimate {A : Type u} [AddCommGroup A] [Finite A]
    (hp : p.Prime) (he : ∀ v : A, p • v = 0) (X : AddMonoid.End A) (k : ℕ)
    (hx : (1 + X) ^ (p ^ k) = 1) :
    Nat.card A ≤ Nat.card (Power.ker X) ^ (p ^ k) := by
  rw [end_pow hp he X k] at hx
  have hzero : X ^ (p ^ k) = 0 := add_left_cancel (hx.trans (add_zero 1).symm)
  have htop : Power.ker (X ^ (p ^ k)) = ⊤ := by
    apply top_unique
    intro v _
    change (X ^ (p ^ k)) v = 0
    rw [hzero, AddMonoid.End.zero_apply]
  have hb := Power.card_ker_pow_le X (p ^ k)
  rwa [htop, AddSubgroup.card_top] at hb

/-- If K has dimension at least p^s + 1 and the index is p^k, the fixed
space dimension c is large enough that the centralizer has order at least p^(s+2). -/
theorem exponent_comparison (hp : p.Prime) {c k : ℕ}
    (h : p ^ s + 1 ≤ c * p ^ k) : s + 2 ≤ k + c := by
  cases c with
  | zero => rw [zero_mul] at h; omega
  | succ c =>
    by_contra! bad
    have hc : c + 1 ≤ p ^ c := Nat.lt_pow_self hp.one_lt
    have hf : p ^ s + 1 ≤ p ^ s := calc
      _ ≤ (c + 1) * p ^ k := h
      _ ≤ p ^ c * p ^ k := Nat.mul_le_mul_right _ hc
      _ = p ^ (c + k) := (pow_add _ _ _).symm
      _ ≤ _ := (Nat.pow_le_pow_iff_right hp.one_lt).mpr (by omega)
    omega

variable {G : Type u} [Group G] [Finite G]

/-- For any p-power that sends x into K, the order of K is bounded by
the corresponding power of the size of its fixed subgroup. -/
theorem fixed_subgroup_bound (hp : p.Prime) (K : Subgroup G)
    [K.Normal] [IsMulCommutative K] (he : ∀ z : K, z ^ p = 1)
    (x : G) (k : ℕ) (hx : x ^ (p ^ k) ∈ K) :
    Nat.card K ≤ Nat.card (K ⊓ Subgroup.centralizer ({x} : Set G) : Subgroup G) ^ (p ^ k) := by
  have he' : ∀ v : Additive K, p • v = 0 := by
    intro v
    apply Additive.toMul.injective
    rw [toMul_nsmul]
    exact he v.toMul
  have hle : K ≤ Subgroup.centralizer (K : Set G) :=
    Subgroup.le_centralizer_iff_isMulCommutative.mpr inferInstance
  have ho := Power.difference_order K x (p ^ k) (hle hx)
  calc
    Nat.card K = Nat.card (Additive K) := Nat.card_congr Additive.ofMul
    _ ≤ Nat.card (Power.ker (Power.difference K x)) ^ (p ^ k) :=
      fixed_point_estimate hp he' _ k ho
    _ ≤ _ := Nat.pow_le_pow_left (Power.card_difference_ker K x) _

/-- Every element has centralizer of order at least p^(s+2) in the presence
of an elementary abelian normal subgroup of order at least p^(p^s+1). -/
theorem centralizer_lower_bound (hp : p.Prime) (hg : IsPGroup p G)
    (K : Subgroup G) [K.Normal] [IsMulCommutative K] (he : ∀ z : K, z ^ p = 1)
    (hK : p ^ (p ^ s + 1) ≤ Nat.card K) (x : G) :
    p ^ (s + 2) ≤ Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  let : Fact p.Prime := ⟨hp⟩
  let C := Subgroup.centralizer ({x} : Set G)
  obtain ⟨d, hd⟩ := (hg.to_subgroup C).exists_card_eq
  have hdv := K.relIndex_dvd_card C
  rw [hd] at hdv
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdv
  obtain ⟨c, hc⟩ := (hg.to_subgroup (K ⊓ C)).exists_card_eq
  have hx : x ^ (p ^ k) ∈ K := by
    rw [← hk]
    exact K.pow_relIndex_mem (K := C) (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  have hf : p ^ (p ^ s + 1) ≤ Nat.card (K ⊓ C : Subgroup G) ^ (p ^ k) :=
    hK.trans (fixed_subgroup_bound hp K he x k hx)
  rw [hc, ← pow_mul, Nat.pow_le_pow_iff_right hp.one_lt] at hf
  change p ^ (s + 2) ≤ Nat.card C
  rw [← K.relIndex_mul_card C, hk, hc, ← pow_add, Nat.pow_le_pow_iff_right hp.one_lt]
  exact exponent_comparison hp hf

/-- Variant phrased entirely in terms of elements of the ambient group. -/
theorem centralizer_lower_bound_of_mem (hp : p.Prime) (hg : IsPGroup p G)
    (K : Subgroup G) [K.Normal] (hab : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x)
    (he : ∀ z ∈ K, z ^ p = 1) (hK : p ^ (p ^ s + 1) ≤ Nat.card K) (x : G) :
    p ^ (s + 2) ≤ Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  let : IsMulCommutative K := Subgroup.le_centralizer_iff_isMulCommutative.mp
    (fun _ hy => Subgroup.mem_centralizer_iff.mpr (fun z hz => hab z hz _ hy))
  apply centralizer_lower_bound hp hg K _ hK x
  intro z
  apply Subtype.ext
  rw [Subgroup.coe_pow, Subgroup.coe_one]
  exact he z z.property

end Kourovka1489.JZCentralizer
