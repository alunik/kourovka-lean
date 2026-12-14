import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-! The divided-difference identity, without denominators. -/

noncomputable section
namespace K20111.Average
open Finset

variable {ι A : Type*} [DecidableEq ι] [CommRing A]
  {z w : ι → A} {s : Finset ι} {D : A} {a : ι}

def Balanced (z w : ι → A) (s : Finset ι) (D : A) : Prop :=
  ∀ u ∈ s, w u * ∏ v ∈ s.erase u, (z u - z v) = D

lemma Balanced.erase (h : Balanced z w s D) (ha : a ∈ s) :
    Balanced z (fun u => w u * (z u - z a)) (s.erase a) D := by
  intro u hu
  obtain ⟨hne, hu⟩ := mem_erase.mp hu
  rw [mul_assoc, Finset.erase_right_comm,
    Finset.mul_prod_erase _ (fun v => z u - z v) (mem_erase.mpr ⟨Ne.symm hne,ha⟩)]
  exact h u hu

lemma cut (z w : ι → A) (_ha : a ∈ s) (n : ℕ) :
    (∑ u ∈ s, w u * z u ^ (n+1)) =
      z a * (∑ u ∈ s, w u * z u ^ n) +
      ∑ u ∈ s.erase a, w u * (z u - z a) * z u ^ n := by
  rw [Finset.sum_erase _ (by simp), Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => by ring

variable [NoZeroDivisors A]

lemma Balanced.const (h : Balanced z w s D) (hz : Function.Injective z)
    (hs : s.Nonempty) : ∑ u ∈ s, w u = if s.card = 1 then D else 0 := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    split_ifs with hc
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
      simpa using h a (by simp)
    have hl : 1 < s.card := by have := card_pos.mpr hs; omega
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hl
    have aux (x : ι) (hx : x ∈ s) :
        (∑ u ∈ s, w u * z u) - (∑ u ∈ s, w u) * z x =
          if s.card - 1 = 1 then D else 0 := by
      have hr := ih (s.erase x) (erase_ssubset hx) (h.erase hx)
        (card_pos.mp (by rw [card_erase_of_mem hx]; omega))
      rw [card_erase_of_mem hx, Finset.sum_erase _ (by simp)] at hr
      simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] using hr
    have hh := (aux a ha).trans (aux b hb).symm
    have hprod := sub_right_inj.mp hh
    exact (mul_eq_zero.mp (show (∑ u ∈ s, w u) * (z a - z b) = 0 by
      rw [mul_sub, hprod, sub_self])).resolve_right (sub_ne_zero.mpr (hz.ne hne))

lemma Balanced.short (h : Balanced z w s D) (hz : Function.Injective z)
    {n : ℕ} (hn : n < s.card) :
    ∑ u ∈ s, w u * z u ^ n = if s.card = n + 1 then D else 0 := by
  induction n generalizing w s with
  | zero => simpa using h.const hz (card_pos.mp hn)
  | succ n ih =>
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < s.card by omega)
    rw [cut z w ha n, ih h (by omega), ite_eq_right (by omega), mul_zero, zero_add,
      ih (h.erase ha) (by rw [card_erase_of_mem ha]; omega), card_erase_of_mem ha]
    split_ifs <;> first | rfl | omega
end K20111.Average
