import Kourovka1489.Runs
import Kourovka1489.HallCongruence

/-! # The total excess over width two
The gain in the Hall parameter at one layer pays for every unit of width
beyond two. No order estimate and no prime threshold enter this argument.
-/
namespace Kourovka1489
open Finset
universe u

namespace Hall
variable {p m a b d : ℕ}

theorem cost_succ (hp : 2 ≤ p) (hd : 3 ≤ d) :
    p^2 + period p + p^d ≤ 1 + p^(d+1) := by
  have ht : p^2 + (p^2-1)*(p-1) ≤ p^3 := by
    calc
      _ ≤ p^2 + p^2*(p-1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
      _ = p^2*(p-1+1) := by ring
      _ = p^3 := by rw [Nat.sub_add_cancel (show 1 ≤ p by omega), pow_succ p 2]
  have he := Nat.pow_le_pow_right (show 0 < p by omega) hd
  have h2 : p^d*2 ≤ p^(d+1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hp
  unfold period
  omega

theorem beyond_two (hp : 2 ≤ p) (hd : 3 ≤ d) :
    count p (m+d) (a+(d-3)) + 1 < count p m a + p^d := by
  induction d, hd using Nat.le_induction with
  | base => exact strict_growth hp le_rfl
  | succ d hd ih =>
    have h1 := one_le (m:=m+d) (a:=a+(d-3)) hp
    have h2 := cost_succ hp hd
    have h3 : count p (m+(d+1)) (a+(d+1-3)) =
        count p (m+d+1) (a+(d-3)) + period p := by
      rw [← Nat.add_assoc, show a+(d+1-3) = a+(d-3)+1 by omega]
      rw [count_eq_add_period, count_eq_add_period p (m+d+1) (a+(d-3)), add_mul, one_mul,
        ← Nat.add_assoc (count p (m+d+1) 0)]
    omega

theorem width_cost (hp : 2 ≤ p)
    (inc : count p m a + p^d ≤ count p (m+d) b + 1) : d ≤ 2 + (b - a) := by
  by_contra! bad
  have h := beyond_two (m:=m) (a:=a) hp (show 3 ≤ d by omega)
  have hmono : count p (m+d) b ≤ count p (m+d) (a+(d-3)) := by
    rw [count_eq_add_period, count_eq_add_period p (m+d) (a+(d-3))]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  omega

end Hall

variable (G : Type u) [Group G] [Finite G] {p m a : ℕ} {f : ℕ → ℕ}

theorem profile_width_cost (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f) (i : ℕ) :
    width G p i ≤ 2 + (f (i+1) - f i) :=
  Hall.width_cost hp.two_le (profile_step G hp hG hf i)

theorem sum_increments {g : ℕ → ℕ} (hg : Monotone g) (n : ℕ) :
    ∑ i ∈ range n, (g (i+1) - g i) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have h1 := hg (Nat.zero_le n)
    have h2 : g n ≤ g (n + 1) := hg (Nat.le_succ n)
    omega

theorem profile_excess (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f) (n : ℕ) :
    ∑ i ∈ range n, (width G p i - 2) ≤ f n := by
  calc
    _ ≤ ∑ i ∈ range n, (f (i+1) - f i) := by
      exact sum_le_sum (fun i _ => by have := profile_width_cost G hp hG hf i; omega)
    _ = f n - f 0 := sum_increments (profile_mono G hp hG hf) n
    _ ≤ _ := Nat.sub_le _ _

theorem coclass_le_wide_add_abundance (hp : p.Prime) (hm : Nat.card G = p ^ m)
    (hf : Profile G p f) (hend : f (Group.nilpotencyClass G) = a) :
    m ≤ Group.nilpotencyClass G + ((wide G p).card + a) := by
  conv_lhs => rw [coclass_sum G hp hm]
  apply Nat.add_le_add_left
  calc
    _ = ∑ i ∈ wide G p, (width G p i - 1) := by
      symm
      unfold wide
      apply sum_subset (filter_subset _ _)
      intro i hi hni
      have h : ¬ 2 ≤ width G p i := fun h => hni (mem_filter.mpr ⟨hi,h⟩)
      omega
    _ = ∑ i ∈ wide G p, (1 + (width G p i - 2)) := by
      apply sum_congr rfl
      intro i hi
      have : 2 ≤ width G p i := (mem_filter.mp hi).2
      omega
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      apply Nat.add_le_add_left
      have h := profile_excess G hp (IsPGroup.of_card hm) hf (Group.nilpotencyClass G)
      rw [hend] at h
      exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)) h

end Kourovka1489
