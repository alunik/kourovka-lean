import Kourovka1489.PowerGroup
import Kourovka1489.OrderArithmetic

/-! # An order estimate from one nonzero homomorphism
The nonkernel elements have order at least p^(q+1). Counting commuting
pairs gives an estimate with one power of p to spare. -/
namespace Kourovka1489.JZ
open Finset

variable {G : Type*} [Group G] [Finite G] {p q d : ℕ}

theorem centralizer_of_pow_ne (hp : p.Prime) (hG : IsPGroup p G) {x : G}
    (hx : x ^ (p^q) ≠ 1) :
    p^(q+1) ≤ Nat.card (Subgroup.centralizer {x}) := by
  let : Fact p.Prime := ⟨hp⟩
  let C := Subgroup.centralizer ({x} : Set G)
  let y : C := ⟨x,Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  obtain ⟨k,hk⟩ := (hG.to_subgroup C).exists_card_eq
  change p^(q+1) ≤ Nat.card C
  rw [hk, Nat.pow_le_pow_iff_right hp.one_lt]
  by_contra! h
  have he := pow_card_eq_one' (x:=y)
  rw [hk] at he
  have he' : y ^ (p^q) = 1 := by
    rw [show p^q = p^k * p^(q-k) by rw [← pow_add, Nat.add_sub_of_le (by omega)],
      pow_mul, he, one_pow]
  exact hx (congrArg Subtype.val he')

theorem power_average (hp : p.Prime) (hG : IsPGroup p G)
    (H : Subgroup G) (hindex : Nat.card G ≤ Nat.card H * p^d)
    (K : Subgroup H) (hlt : K < ⊤) (hne : ∀ x : H, x ∉ K → (x : G) ^ (p^q) ≠ 1) :
    p^q ≤ Nat.card (ConjClasses G) * p^d := by
  classical
  let := Fintype.ofFinite H
  let s := (univ : Finset H).filter (fun x => x ∉ K)
  have hs : Nat.card H ≤ s.card * p := by
    have h := Power.subgroup_step hp (hG.to_subgroup H) hlt
    rw [Subgroup.card_top] at h
    have hs' : Nat.card H = Nat.card K + s.card := by
      have hh := card_filter_add_card_filter_not (s:=univ) (fun x : H => x ∈ K)
      rw [card_univ, ← Nat.card_eq_fintype_card] at hh
      have hc : (univ.filter (fun x : H => x ∈ K)).card = Nat.card K := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hc] at hh
      exact hh.symm
    have := Nat.mul_le_mul_left (Nat.card K) hp.two_le
    have := Nat.mul_le_mul_left s.card hp.two_le
    omega
  have hsum := Power.count_in_subgroup H
  rw [Nat.card_sigma] at hsum
  have hle : s.card * p^(q+1) ≤ Nat.card (ConjClasses G) * Nat.card G := by
    calc
      _ = ∑ _x ∈ s, p^(q+1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ s, Nat.card (Subgroup.centralizer ({(x : G)} : Set G)) :=
        sum_le_sum (fun x hx => centralizer_of_pow_ne hp hG (hne x (mem_filter.mp hx).2))
      _ ≤ ∑ x : H, Nat.card (Subgroup.centralizer ({(x : G)} : Set G)) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := hsum
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α:=H))
  calc
    _ ≤ (s.card*p)*p^q := Nat.mul_le_mul_right _ hs
    _ = s.card * p^(q+1) := by rw [mul_assoc, pow_succ']
    _ ≤ _ := hle
    _ ≤ Nat.card (ConjClasses G) * (Nat.card H * p^d) := Nat.mul_le_mul_left _ hindex
    _ = _ := by ring

end Kourovka1489.JZ
