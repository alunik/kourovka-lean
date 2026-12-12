import Kourovka1489.OrderGrowth
import Kourovka1489.PCentralPower
import Kourovka1489.JZFrattini
import Kourovka1489.JZSectionFrattini

/-! # The numerical conclusion for a sufficiently deep power series -/
namespace Kourovka1489.JZ
open PCentral

variable {G : Type*} [Group G] [Finite G] {p m a s k t : ℕ}

theorem rank_F (hp : p.Prime) (D : Subgroup G) [D.Normal] (n : ℕ) :
    (F p D (n+1)).relIndex (F p D n) ≤ Nat.card (F p D n ⧸ frattini (F p D n)) := by
  let H := F p D n
  let K := F p D (n+1)
  have hf : frattini H ≤ K.subgroupOf H := by
    refine JZSection.frattini_le_of_powers_and_commutators hp _ ?_ ?_
    · exact fun x => pow_mem_F_succ p D x.property
    · rw [Subgroup.subgroupOf, ← Subgroup.map_le_iff_le_comap, H.map_subtype_commutator]
      exact (Subgroup.commutator_mono_right (F_le p D n)).trans (comm_le_F_succ p D n)
  rw [← Subgroup.index_eq_card]
  exact Subgroup.index_antitone hf

theorem order_from_tail (hp : p.Prime) (hm : Nat.card G = p^m)
    (hk : Nat.card (ConjClasses G) = Hall.count p m a)
    (ht : (6*a+8)*p^2 < t) (ht' : t ≤ (6*a+8)*p^3)
    (D : Subgroup G) [D.Normal] (hk0 : 0 < k ∨ Odd p)
    (hi : Nat.card G ≤ Nat.card (F p D k)*p^(4*t))
    (hr : Nat.card (F p D k ⧸ frattini (F p D k)) ≤ p^t)
    (hpow : ∀ n ≥ k, F p D (n+1) ≤ pPowers p (F p D n)) :
    m ≤ 25*(6*a+8)^2 * p^6 := by
  let S : ℕ → Subgroup G := fun n => F p D (k+n)
  let : ∀ n, (S n).Normal := fun n => F_normal p D (k+n)
  have h : PowerChain p S := by
    constructor
    · intro n
      exact le_antisymm (hpow (k+n) (by omega)) (pPowers_le_F_succ p D _)
    · intro n x hx y hy
      have hkn : 0 < k+n ∨ Odd p := hk0.imp_left (by omega)
      exact pow_mul_mod p D hkn hx hy
  obtain ⟨q,hq,hc⟩ := h.exponent_data hp hm (d:=4*t) hi (t:=t) ((rank_F hp D k).trans hr)
  rw [hk] at hc
  exact polynomial_bound hp ht ht' le_rfl hq hc

theorem index_bounds (hp : p.Prime) (hm : Nat.card G = p^m)
    (hk : Nat.card (ConjClasses G) = Hall.count p m a) (ht : (6*a+8)*p^2 < p^s) :
    let D := gamma G (p^s-1)
    Nat.card G ≤ Nat.card D*p^(4*p^s) ∧ Nat.card G ≤ Nat.card (F p D 1)*p^(4*p^s) := by
  intro D
  have ha := threshold_pos hp ht
  have hindex : Nat.card G ≤ Nat.card D*p^(3*p^s) :=
    (index_gamma hp hm hk (p^s-1)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by omega)))
  have hr : (F p D 1).relIndex D ≤ p^(p^s) := (rank_F hp D 0).trans (rank_gamma hp hm hk ht)
  have he := Subgroup.relIndex_mul_card (F p D 1) D
  rw [inf_eq_left.mpr (F_le p D 1)] at he
  refine ⟨hindex.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by omega))),?_⟩
  calc
    _ ≤ Nat.card D*p^(3*p^s) := hindex
    _ = ((F p D 1).relIndex D * Nat.card (F p D 1))*p^(3*p^s) := by rw [he]
    _ ≤ (p^(p^s) * Nat.card (F p D 1))*p^(3*p^s) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)
    _ = _ := by rw [mul_comm (p^(p^s)), mul_assoc, ← pow_add, show p^s+3*p^s=4*p^s by omega]

end Kourovka1489.JZ
