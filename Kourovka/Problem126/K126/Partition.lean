import K126.Orbit

/-! Disjoint seven-element orbits, and summation along an orbit in reverse order. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace K126

variable {G : Type} [Group G] {z : G}

theorem sum_orbits (hz : orderOf z = 7) (t : G → k)
    (_ht : (Function.support t).Finite) (U : Finset G)
    (hU : Function.support t ⊆ ↑U) (stable : tr z U = U) :
    (∑ O ∈ (U.powersetCard 7).filter (fun O => tr z O = O), ∑ h ∈ O, t h) = ∑ᶠ h : G, t h := by
  let S := (U.powersetCard 7).filter (fun O => tr z O = O)
  have unique (O : Finset G) (hO : O ∈ S) (x : G) (hx : x ∈ O) : orb z x = O := by
    obtain ⟨ho, he⟩ := mem_filter.mp hO
    exact orb_eq hz he (mem_powersetCard.mp ho).2 hx
  have separate : (↑S : Set (Finset G)).PairwiseDisjoint id := by
    intro O hO P hP hne
    apply Finset.disjoint_left.mpr
    intro x hx hpx
    exact hne ((unique O hO x hx).symm.trans (unique P hP x hpx))
  have cover : S.biUnion id = U := by
    ext x
    constructor
    · intro h
      obtain ⟨O, hO, hx⟩ := mem_biUnion.mp h
      exact (mem_powersetCard.mp (mem_filter.mp hO).1).1 hx
    · intro hx
      refine mem_biUnion.mpr ⟨orb z x, mem_filter.mpr ⟨?_, tr_orb hz x⟩, mem_orb z x⟩
      refine mem_powersetCard.mpr ⟨?_, orb_card hz x⟩
      intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact tr_pow_of_mem stable hx i
  have hsum := Finset.sum_biUnion (f := t) separate
  rw [cover] at hsum
  rw [finsum_eq_sum_of_support_subset t (s := U) hU]
  exact hsum.symm

theorem orbit_norm (hz : orderOf z = 7) (t : G → k) (O : Finset G)
    (ho : O.card = 7) (he : tr z O = O) (x : G) (hx : x ∈ O) :
    (∑ i ∈ Finset.range 7, t ((z ^ i)⁻¹ * x)) = ∑ h ∈ O, t h := by
  have hz' : orderOf z⁻¹ = 7 := by rw [orderOf_inv, hz]
  have hi := tr_inv z O
  rw [he] at hi
  rw [← orb_eq hz' hi ho hx, orb, Finset.sum_image (orb_inj hz' x)]
  simp only [inv_pow]

end K126

