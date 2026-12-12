import Kourovka1489.GapChoice
import Kourovka1489.GradedFusionPrefix
import Kourovka1489.GradedFusion
import Kourovka1489.GradedVariation
import Kourovka1489.VariationMod

/-! # The group-theoretic alternative for a gap of at least two -/
namespace Kourovka1489.Pair
open Kourovka1489.Graded Finset
universe u

variable (Q : Type u) [Group Q] [Finite Q] {p b i g j N C : ℕ} {f : ℕ → ℕ}

theorem gap_alternative (hp : p.Prime) (hQ : IsPGroup p Q) (ho : Odd p)
    (hf : Profile Q p f) (hc : Group.nilpotencyClass Q = j+1)
    (hi : 1 ≤ i) (hj : j = i+g+1) (hg : 0 < g)
    (di : i ∈ doublesAt Q p f b) (dj : j ∈ doublesAt Q p f b)
    (hthin : ∀ n, i < n → n < j → width Q p n = 1)
    (hsmall : g ≤ p^7) (hw : (wide Q p).card ≤ N)
    (hk : Nat.card (ConjClasses Q) ≤ C*p^3) (hlarge : 2*budget N C+2 < p) :
    2 ≤ width Q p g ∧ width Q p 0 ≠ 3 ∧
      ∀ D, 1 ≤ D → D < g → width Q p D ≠ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent Q := hQ.isNilpotent
  have hij : i < j := by omega
  have hd := (mem_filter.mp dj).2.2.2
  have hgap := consecutive_doubles_odd Q hp hQ hf di dj hij (by
    intro k hik hkj hk'
    have := (mem_filter.mp hk').2.2.2
    have := hthin k hik hkj
    omega)
  have hg' : Even g := Nat.even_iff.mpr (by omega)
  have hs := gap_small hQ ho hc hj hg hsmall hw hk hthin hd.ge
  obtain ⟨x,hx⟩ := hs.avoid (by omega)
  have hw₁ := hthin (i+1) (by omega) (by omega)
  have hel := elementary_of_line hp hQ hw₁
  have hX := active hx le_rfl hij hel
  have hel' : Elementary Q p (j-1+1) := hel.mono (by omega)
  obtain ⟨v,hv,hv'⟩ := active hx (show i ≤ j-1 by omega) (by omega) hel'
  rw [show j-1+1=j by omega] at hv
  obtain ⟨hf₁,hf₂,-⟩ := double_interval Q hp hQ hf di dj
    (show i ≤ i+1 by omega) (by omega)
  have hDi := finrank_free_double hQ hf hi di
  have hDj := finrank_free_double hQ hf (by omega) dj
  have hdet := detect_gen_free_double hQ hf di hw₁ (hf₂.trans hf₁.symm)
  have hcov := cover_gen_free_double hQ hf (by omega) dj
  obtain ⟨y,hy,hxy,hA,hB⟩ := choose_outside hQ _ hs hlarge hDi hw₁ hDj hdet hcov x hv hv'
  obtain ⟨hr,hchoice⟩ := triple_variation Q hQ ho hj hg hg' hDj hthin x y hX hA ⟨v,hv,hv',hB⟩
    (fun n h₁ h₂ => ⟨outside_kernel hx h₁.le (by omega),outside_kernel hy h₁.le (by omega),
      outside_kernel hxy h₁.le (by omega)⟩)
  have hbot : gamma Q (j+1) = ⊥ := by
    rw [← hc]
    exact Subgroup.lowerCentralSeries_nilpotencyClass
  have hcard := factor_card Q hp hQ j
  rw [hbot,Subgroup.card_bot,mul_one,hd] at hcard
  have himp (hcase : width Q p 0 = 3 ∨ ∃ D, 1 ≤ D ∧ D < g ∧ width Q p D = 2)
      (z : Q) (hz : z ∉ exceptions Q p i j) (hgood : Good Q p i g j z) : False := by
    obtain ⟨u,hu,hne,hzero,honto⟩ := hgood
    have hcz : Nat.card (Subgroup.centralizer {z}) ≤ p^3 := le_of_not_gt (fun h => hz (.inr h))
    exact Variation.impossible_mod hp hQ hi hg hj hbot hcard hcase
      (outside_first hz hij hel) hcz hthin
      (fun s h₁ h₂ => outside_kernel hz h₁.le (by omega)) hu hne hzero honto
  have hn : ¬ (width Q p 0 = 3 ∨ ∃ D, 1 ≤ D ∧ D < g ∧ width Q p D = 2) := by
    intro h
    rcases hchoice with h'|h'|h'
    · exact himp h x hx h'
    · exact himp h y hy h'
    · exact himp h (x*y) hxy h'
  exact ⟨hr,fun h => hn (.inl h),fun D h₁ h₂ h₃ => hn (.inr ⟨D,h₁,h₂,h₃⟩)⟩

end Kourovka1489.Pair
