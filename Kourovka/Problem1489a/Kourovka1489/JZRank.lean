import Kourovka1489.JZArithmetic
import Kourovka1489.JZCount
import Kourovka1489.QuotientLaw

/-! # Rank obstruction in an arbitrary quotient
This is the numerical contradiction in the proof of the order bound.
-/
namespace Kourovka1489.JZ
open Finset

variable {p a b m s : ℕ} {G : Type*} [Group G] [Finite G]

theorem centralizer_threshold (hp : p.Prime) (hm : Nat.card G = p^m)
    (hk : Nat.card (ConjClasses G) = Hall.count p m a)
    (hc : 1 ≤ Group.nilpotencyClass G)
    (hu : Group.nilpotencyClass G ≤ 2*p^s ∨
      (p=2 ∧ Group.nilpotencyClass G ≤ 3*p^s))
    (hM : ∀ x : G, p^(s+2) ≤ Nat.card (Subgroup.centralizer {x})) :
    p^s ≤ (6*a+8)*p^2 := by
  let z := ∑ i ∈ Ico 1 (Group.nilpotencyClass G), (p ^ width G p i - 1)
  have hG := IsPGroup.of_card hm
  obtain ⟨f,hf⟩ := exists_profile G hp hG
  have he := profile_last G hp hm hf hk
  have h1 := profile_width_cost G hp hG hf 0
  have h2 : f (0+1) ≤ f (Group.nilpotencyClass G) := profile_mono G hp hG hf hc
  have hw : width G p 0 ≤ 2+a := by omega
  have hl := JZCount.class_count_lower G hp hG hc hM
  have hZ : (p-1)*(p^s*p) + z ≤ Hall.count p m a := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [hk, pow_succ p (s+1), pow_succ p s] at hl
    change (p-1)*(p^s*p*p) + p*(1+z) ≤ _ at hl
    linarith
  exact threshold hp.two_le hu hw (inner_lower hp hm hc) hZ (hall_upper hp.two_le m a)

theorem quotient_threshold (hp : p.Prime) (hm : Nat.card G = p^m)
    (hk : Nat.card (ConjClasses G) = Hall.count p m a)
    (N : Subgroup G) [N.Normal]
    (hc : 1 ≤ Group.nilpotencyClass (G ⧸ N))
    (hu : Group.nilpotencyClass (G ⧸ N) ≤ 2*p^s ∨
      (p=2 ∧ Group.nilpotencyClass (G ⧸ N) ≤ 3*p^s))
    (hM : ∀ x : G ⧸ N, p^(s+2) ≤ Nat.card (Subgroup.centralizer {x})) :
    p^s ≤ (6*a+8)*p^2 := by
  obtain ⟨n,b,hb,hn,hk'⟩ := quotient_abundance hp hm hk N
  exact (centralizer_threshold hp hn hk' hc hu hM).trans (Nat.mul_le_mul_right _ (by omega))

theorem choose_power (hp : p.Prime) (a : ℕ) :
    ∃ s : ℕ, (6*a+8)*p^2 < p^s ∧ p^s ≤ (6*a+8)*p^3 := by
  let n := (6*a+8)*p^2
  refine ⟨Nat.log p n + 1, Nat.lt_pow_succ_log_self hp.one_lt n, ?_⟩
  have ho := hp.pos
  have hn : n ≠ 0 := by unfold n; positivity
  rw [pow_succ p (Nat.log p n), pow_succ p 2, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self p hn)

end Kourovka1489.JZ
