import K1798.Variety
import K1798.Uniform
import K1798.Evaluations
import K1798.Cosets
import K1798.CenterSquare
import K1798.Central

namespace K1798
universe u
open scoped commutatorElement
set_option autoImplicit false

theorem small_maxN {G : Type u} [Group G] [Group.FG G] (hs : SmallVar G)
    (hab : ∀ {A : Type u} [CommGroup A], Countable (Subgroup (A × A)) → Group.FG A) :
    MaxN G := by
  classical
  intro N hn hm
  by_contra h
  have hu (i : ℕ) : ∃ y, (∃ k, y ∈ N k) ∧ y ∉ N i := by
    by_contra hc
    apply h
    refine ⟨i, fun j hij => le_antisymm ?_ (hm hij)⟩
    intro y hy
    exact Classical.byContradiction fun hny => hc ⟨y, ⟨j, hy⟩, hny⟩
  obtain ⟨P, hP, hp, hi⟩ := polynomialGroup G
  obtain ⟨B, j, hb⟩ := uniform N hn hm P (hs.normal_count ((InVar.power G).sub P))
  obtain ⟨X, hx⟩ := Monoid.exists_of_isMulFG G
  let S : Finset G := insert 1 ((B.product X).image fun p => p.1 * p.2)
  have hS : 1 ∈ S := Finset.mem_insert_self _ _
  obtain ⟨L, n, hl, hlarge, hcomm⟩ := eval_bound N hn hm hu P hp hi B j hb S hS
  let hN := hn n
  obtain ⟨H, hH⟩ := commCover (N n) L
  have hcover (t : G) (ht : t ∈ S) : ∃ b ∈ B, t * b⁻¹ ∈ H := by
    obtain ⟨b, hbB, hbt⟩ := hcomm t ht
    exact ⟨b, hbB, (hH _).mpr hbt⟩
  have hindex : H.FiniteIndex := by
    refine cosetCover H B X hx (hcover 1 hS) ?_
    intro b hbB x hxX
    exact hcover _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(b, x), Finset.mem_product.mpr ⟨hbB, hxX⟩, rfl⟩))
  have hc : ∀ y ∈ L, ∀ h ∈ H, ⁅y, h⁆ ∈ N n := fun y hy a ha => (hH a).mp ha y hy
  let q := QuotientGroup.mk' (N n)
  have hV : InVar G (G ⧸ N n) := (InVar.self G).image q (QuotientGroup.mk'_surjective _)
  have hvc := (hV.sub (H.map q)).square
  have hcoun := hs.normal_count hvc
  obtain ⟨i, hiL⟩ := central_bound N hn hm L hl n H hc
    (fun Z hz hz' => center_square (H.map q) Z hz hz' hcoun hab)
  obtain ⟨y, hy, hny⟩ := hlarge i
  exact hny (hiL hy)
end K1798
