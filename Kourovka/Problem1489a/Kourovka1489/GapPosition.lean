import Kourovka1489.OddBlocks
import Kourovka1489.VariationCase
import Kourovka1489.GradedFusionFirst
import Kourovka1489.Adjacent

/-! # A separated pair forces two generators and identifies the gap -/
namespace Kourovka1489
open Finset
universe u
variable (G : Type u) [Group G] [Finite G] {p i j D b N C : ℕ} {f : ℕ → ℕ}

theorem sep_gap (hp : p.Prime) (hG : IsPGroup p G) (ho : Odd p)
    (hf : Profile G p f) (hi : 1 ≤ i) (hj : i+1 < j)
    (di : i ∈ doublesAt G p f b) (dj : j ∈ doublesAt G p f b)
    (hn : ∀ k, i < k → k < j → k ∉ doublesAt G p f b)
    (hc : Group.nilpotencyClass G < p^7) (hw : (wide G p).card ≤ N)
    (hk : Nat.card (ConjClasses G) ≤ C*p^3) (hlarge : 2*Pair.budget N C+2 < p)
    (hfirst : width G p 0 ≤ 3) (hrest : ∀ k, 1 ≤ k → k < Group.nilpotencyClass G → width G p k ≤ 2) :
    width G p 0 = 2 ∧ 2 ≤ width G p (j-i-1) ∧
      ∀ k, 1 ≤ k → k < j-i-1 → width G p k = 1 := by
  let g := j-i-1
  have he : j = i+g+1 := by unfold g; omega
  have hcl : j < Group.nilpotencyClass G := mem_range.mp (mem_filter.mp (mem_filter.mp dj).1).1
  have ht : j+1 ≤ Group.nilpotencyClass G := hcl
  let Q := «prefix» G (j+1)
  have hQ : IsPGroup p Q := hG.to_quotient _
  obtain ⟨φ,hφ,_,_,hmap⟩ := exists_prefix_profile G hp hG hf ht
  have hthin : ∀ n, i < n → n < j → width Q p n = 1 := by
    intro n hin hnj
    rw [show width Q p n = width G p n from prefix_width G hp hG (by omega)]
    have hn' := hnj.trans hcl
    have := width_pos G hp hG hn'
    obtain ⟨h₁,h₂,_⟩ := double_interval G hp hG hf di dj hin.le hnj.le
    by_contra! h
    exact hn n hin hnj (free_wide_mem G hp hG hf hn' (by omega) h₁ h₂)
  have hwQ : (wide Q p).card ≤ N := by
    rw [show wide Q p = _ from prefix_wide G hp hG ht]
    exact (card_le_card (show wideBefore G p (j+1) ⊆ wide G p from
      filter_subset_filter _ (range_mono ht))).trans hw
  have hkQ := (prefix_class_le G (j+1)).trans hk
  obtain ⟨hwg,hn3,hsmall⟩ := Pair.gap_alternative Q hp hQ ho hφ (prefix_class G hp hG ht)
    hi he (by unfold g; omega) (hmap i (by omega) b di) (hmap j (by omega) b dj)
    hthin (by omega) hwQ hkQ hlarge
  have hge := two_le_first_width G hp hG (by omega)
  rw [prefix_width G hp hG (show 0 < j+1 by omega)] at hn3
  rw [prefix_width G hp hG (show g < j+1 by omega)] at hwg
  refine ⟨by omega,hwg,?_⟩
  intro k hk1 hkg
  have hk' : k < g := hkg
  have hh := hsmall k hk1 hk'
  rw [prefix_width G hp hG (show k < j+1 by omega)] at hh
  have h₁ := hrest k hk1 (by omega)
  have h₂ := width_pos G hp hG (i:=k) (by omega)
  omega

theorem bound_terminal (hp : p.Prime) (hp5 : 5 ≤ p) (hG : IsPGroup p G)
    (hk : Nat.card (ConjClasses G) < p^4) (h0 : width G p 0 = 2)
    (hj : j < Group.nilpotencyClass G) (hd : 2 ≤ width G p j) :
    j+1 ≤ 8*p+12 := by
  by_cases ht : 2 ≤ j+1
  swap
  · omega
  have hQ := hG.to_quotient (gamma G (j+1))
  have hc := prefix_class G hp hG (show j+1 ≤ Group.nilpotencyClass G from hj)
  rw [← hc]
  apply Power.class_bound_of_average hp hp5 hQ ((prefix_class_le G (j+1)).trans_lt hk)
  · rw [prefix_card G hp hG, RunCount.prefix_gamma_card G hp hG ht, ← pow_add,
      Nat.pow_le_pow_iff_right hp.one_lt]
    have h1 := Adjacent.width_one_le G hp hG h0
    have hz : level G p 0 = 0 := by simp [level]
    have h2 : level G p 2 ≤ 3 := by rw [level_succ,level_succ,hz,h0]; omega
    omega
  · rw [hc, Nat.add_sub_cancel, RunCount.prefix_gamma_card G hp hG (Nat.le_succ j),
      level_succ, Nat.pow_le_pow_iff_right hp.one_lt]
    omega

end Kourovka1489
