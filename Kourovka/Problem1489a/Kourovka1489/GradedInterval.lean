import Kourovka1489.GradedLengths
import Kourovka1489.GradedKernels

/-! Two-step centralizers on a string of any length up to p^r. -/

namespace Kourovka1489.Graded

open Finset Jacobi
open scoped Classical

/-- A block of N consecutive singleton factors immediately before a wide factor.
Here N need not be a prime power. Indices use the group convention of Series. -/
theorem card_transitionKernel_length (G : Type*) [Group G] [Finite G]
    {p r j N : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (hp : Odd p) (hN : N ≤ p ^ r) (hj : N ≤ j)
    (hlines : ∀ i, j - N ≤ i → i < j → width G p i = 1)
    (hwide : 2 ≤ width G p j) :
    ((Ico 1 N).image fun k => transitionKernel G (j-1-k)).card ≤
      Lengths.bound r ((Ico 1 N).filter fun n => 2 ≤ width G p n).card := by
  by_cases hpos : 0 < N
  swap
  · have h0 : N = 0 := by omega
    simp [h0]
  let : Group.IsNilpotent G := hG.isNilpotent
  have hel : Elementary G p (j - N) :=
    elementary_of_line Fact.out hG (hlines _ le_rfl (by omega))
  have hline (k : ℕ) (hk : k < N) : Module.finrank (ZMod p) (W G p (j-k)) = 1 := by
    rw [show j-k = j-1-k+1 by omega, finrank_eq_width hG (hel.mono (j := j-1-k) (by omega))]
    exact hlines _ (by omega) (by omega)
  choose! u hu hspan using fun k hk => exists_generator (hline k hk)
  have hg := generated G p
  have hrange (k : ℕ) (hk : k < N) :
      LinearMap.range ((bracketMap (ZMod p) (u k)).comp (gen G p)) = W G p (j-k+1) :=
    hg.range_eq (show 0 < j-k by omega) (hspan k hk)
  have hD : 2 ≤ Module.finrank (ZMod p)
      (LinearMap.range ((bracketMap (ZMod p) (u 0)).comp (gen G p))) := by
    rw [hrange 0 hpos, Nat.sub_zero, finrank_eq_width hG (hel.mono (j := j) (by omega))]
    exact hwide
  let pull := fun S : Submodule (ZMod p) (W G p 1) => (first p) ⁻¹' (S : Set (W G p 1))
  have hforms (k : ℕ) (hk : k ∈ Ico 1 N) :
      ∃ f : Module.Dual (ZMod p) (W G p 1), f ≠ 0 ∧
        transitionKernel G (j-1-k) = pull (LinearMap.ker f) ∧
        ∀ e, ⁅u k,gen G p e⁆ = f e • u (k-1) := by
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hk
    have hprev : k-1 < N := by omega
    have hr : LinearMap.range ((bracketMap (ZMod p) (u k)).comp (gen G p)) =
        Submodule.span (ZMod p) {u (k-1)} := by
      rw [hrange k hhi, show j-k+1 = j-(k-1) by omega]
      exact hspan _ hprev
    obtain ⟨f,hf,hker,htr⟩ := transition_form _ (hu _ hprev) hr
    refine ⟨f,hf,?_,htr⟩
    rw [transitionKernel_eq (hel.mono (j := j-1-k+1) (by omega)), show j-1-k+1 = j-k by omega]
    exact congrArg pull ((gradeKernel_eq (hspan k hhi)).trans hker)
  choose! forms hne hker htr using hforms
  have himg : ((Ico 1 N).image fun k => transitionKernel G (j-1-k)) =
      ((Ico 1 N).image fun k => LinearMap.ker (forms k)).image pull := by
    rw [Finset.image_image]
    exact image_congr hker
  rw [himg]
  let K := RatFunc (ZMod p)
  let L := RatFunc K
  have : Infinite K := Algebra.Transcendental.infinite (ZMod p) K
  have ht : Transcendental K (RatFunc.X : L) := RatFunc.transcendental_X
  refine card_image_le.trans (Lengths.card_kernels hp hN ht forms _ hne ?_)
  intro n hn hnr hnb
  have hW : Module.finrank (ZMod p) (W G p (n+1)) ≤ 1 := by
    apply (finrank_le_width hG n).trans
    by_contra! h
    exact hnb (mem_filter.mpr ⟨mem_Ico.mpr ⟨hn,hnr⟩,h⟩)
  obtain ⟨ψ,hψ,he⟩ := rational_identity L (gen G p) (W G p) u forms n hg.first hg.step hD hW
    (fun k hk => htr k (mem_Ico.mpr ⟨(mem_Icc.mp hk).1, lt_of_le_of_lt (mem_Icc.mp hk).2 hnr⟩))
  refine ⟨ψ,hψ,?_⟩
  intro x y hx₀ hx
  refine Eq.trans ?_ (he x y hx₀ hx)
  apply sum_congr rfl
  intro k _
  simp only [Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast]

end Kourovka1489.Graded
