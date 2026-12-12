import Kourovka1489.OrderStart
import Kourovka1489.JZSectionPower
import Kourovka1489.PCentralPropagation
import Kourovka1489.DoubleCriterion

/-! # Polynomial order bound for arbitrary abundance

This establishes the input from Theorem 1.4 of Jaikin-Zapirain with a
larger explicit coefficient. We use the power maps on the lower p-central
series directly in place of the rank theory of powerful groups.
-/
namespace Kourovka1489
open JZ PCentral
universe u

theorem order_bound {G : Type u} [Group G] [Finite G] {p m a : ℕ} (hp : p.Prime)
    (hm : Nat.card G = p^m) (hk : Nat.card (ConjClasses G) = Hall.count p m a) :
    m ≤ 25*(6*a+8)^2 * p^6 := by
  let : Fact p.Prime := ⟨hp⟩
  have hG := IsPGroup.of_card hm
  let : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨s,ht,ht'⟩ := choose_power hp a
  let i := p^s-1
  let D := gamma G i
  have hi : i+1 = p^s := Nat.sub_add_cancel (pow_pos hp.pos s)
  have hr : Nat.card (D ⧸ frattini D) ≤ p^(p^s) := rank_gamma hp hm hk ht
  have hr' : Nat.card (D ⧸ frattini D) ≤ p^(i+1) := by rw [hi]; exact hr
  obtain ⟨h1,h2⟩ := index_bounds hp hm hk ht
  have he := JZSection.F_one_eq_frattini hp hG D
  rcases hp.eq_two_or_odd with htwo | hodd
  · subst p
    have hs : Nat.card (F 2 D 1 ⧸ frattini (F 2 D 1)) ≤ 2^(2^s) := by
      rw [he]
      exact rank_second hp hm hk ht rfl
    have hs' : Nat.card (F 2 D 1 ⧸ frattini (F 2 D 1)) ≤ 2^(i+1) := by rw [hi]; exact hs
    have hbase : F 2 D (1+1) ≤ pPowers 2 (F 2 D 1) := by
      rw [F_succ, sup_le_iff, Subgroup.commutator_comm]
      exact ⟨le_rfl, JZSection.commutator_frattini_le_squares hG (F 2 D 1) he hr' hs'⟩
    exact order_from_tail hp hm hk ht ht' D (k:=1) (.inl (by decide)) h2 hs
      (fun _ hn => F_succ_le_pPowers_of_le 2 D (.inl (by decide)) hbase hn)
  · have hbase : F p D (0+1) ≤ pPowers p (F p D 0) := by
      rw [F_zero]
      exact he.le.trans (JZSection.frattini_le_pPowers_of_rank hp hG hr')
    exact order_from_tail hp hm hk ht ht' D (k:=0) (.inr (Nat.odd_iff.mpr hodd)) h1 hr
      (fun _ hn => F_succ_le_pPowers_of_le p D (.inr (Nat.odd_iff.mpr hodd)) hbase hn)

theorem polynomial_order : PolynomialOrder.{u} := by
  intro a
  refine ⟨25*(6*a+8)^2,?_⟩
  intro p n e hp he G _ _ hm hk
  exact order_bound (a:=a) hp hm (by rw [Hall.count_eq he,hk])

theorem uniform_of_bounded_free_doubles (h : BoundedFreeDoubles.{u}) : UniformCoclass.{u} :=
  uniform_of_order_and_doubles polynomial_order h

theorem uniform_iff_bounded_free_doubles : UniformCoclass.{u} ↔ BoundedFreeDoubles.{u} := by
  refine ⟨?_,uniform_of_bounded_free_doubles⟩
  intro hu a
  obtain ⟨B,hB⟩ := doubles_of_uniform hu a
  exact ⟨B,0,fun p hp _ => hB p hp⟩

end Kourovka1489
