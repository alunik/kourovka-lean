import Kourovka1490.Assembly
import Kourovka1490.TerminalGroup

namespace Kourovka1490
open Kourovka1489
universe u
variable {p m a j d : ℕ} {G : Type u} [Group G] [Finite G]
theorem late_detect_direct (hp : p.Prime) (hg : Nat.card G = p^m)
    (hk : Nat.card (ConjClasses G) = Hall.count p m a)
    (hlarge : 2*3+6*a+4+4*kernelBudget 3 < p) (hpoly : 25*(6*a+8)^2 < p)
    (hj : 4*a+6 < j) (hc : j < Group.nilpotencyClass G) (hfirst : width G p 0 = 2)
    (hs : ∀ i, 1 ≤ i → i < j-1 → width G p i = 1)
    (hd : 2 ≤ width G p (j-1)) (hdj : j-1 ≤ d) (hcd : d < Group.nilpotencyClass G)
    (hwd : 2 ≤ width G p d) : Detect G d := by
  have hgp : IsPGroup p G := IsPGroup.of_card hg
  have hp' := Count.large_prime hpoly
  obtain ⟨hb,hw⟩ := Count.first_position G hp hg hk hlarge hpoly (j:=j)
    (by omega) hc.le hs hd
  by_cases h : ∃ i, j ≤ i ∧ i < Group.nilpotencyClass G ∧ 2 ≤ width G p i
  · obtain ⟨i,hi,hc',hwi⟩ := h
    obtain ⟨s,hsj,hsi,hws,ht⟩ := choose_next hp hgp hc' hwi hi
    obtain ⟨hgap,_,_⟩ := Count.second_position G hp hg hk hlarge hpoly
      (j:=j) (r:=s+1) hj (by omega) (by omega) hfirst hs hd ht hws
    have hn := ht j le_rfl (by omega)
    have hdet := first_detect hp hg hk hlarge hpoly hj hc hfirst hs hd hn
    have hjp : j = p := by
      have hor := Diamond.group_alternatives hp (by omega) hgp (j:=j)
        (by omega) (by omega) hfirst hs hw hdet hn
        (ht _ (by omega) (by omega)) (by rw [ht _ (by omega) (by omega)]; decide)
      omega
    subst j
    exact (Terminal.no_second G hp hg hk hlarge hpoly (r:=s+1)
      (by omega) (by omega) hfirst hs hd ht hws).elim
  · have hn : width G p j = 1 := by
      have hw' := width_pos G hp hgp hc
      have hf : ¬ 2 ≤ width G p j := fun hh => h ⟨j,le_rfl,hc,hh⟩
      omega
    have he : d = j-1 := by
      have hnot : ¬ j ≤ d := fun h' : j ≤ d => h ⟨d,h',hcd,hwd⟩
      omega
    rw [he]
    exact first_detect hp hg hk hlarge hpoly hj hc hfirst hs hd hn

theorem uniform_of_initial (hi : InitialWidths.{u}) :
    UniformCoincidence.{u} := by
  apply wide_reduction.mpr
  intro a
  obtain ⟨b,p₀,hb⟩ := hi a (4*a+6)
  refine ⟨b, p₀ + (2*3+6*a+4+4*kernelBudget 3) + 25*(6*a+8)^2 + 1, ?_⟩
  intro p n e hp hlow he G _ _ hg hk d hd hdb hc hw
  have hk' : Nat.card (ConjClasses G) = Hall.count p (2*n+e) a := by rw [Hall.count_eq he,hk]
  obtain ⟨hfirst,hsmall⟩ := hb p _ hp (by omega) G hg hk' d hdb (by omega) hw
  obtain ⟨s,hs,hst,hws,hprev⟩ := choose_next hp (IsPGroup.of_card hg)
    (show d < Group.nilpotencyClass G by omega) hw hd
  have hj : 4*a+6 < s+1 := by
    by_contra! h
    have := hsmall s hs (by omega)
    omega
  exact late_detect_direct hp hg hk' (by omega) (by omega) hj (by omega) hfirst
    hprev hws hst (by omega) hw

#print axioms uniform_of_initial
end Kourovka1490
