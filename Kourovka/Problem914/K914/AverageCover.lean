import K914.Family
import K914.ChartSquare
import K914.PairSupport

/-! Finite matched covers with both projections in the pair kernels. -/

set_option autoImplicit false
open scoped commutatorElement
namespace K914.Average

variable {G : Type*} [Group G] {ι : Type} {π : Set ℕ}
  {F : ι → Subgroup G} {i j : ι} {p : ℕ}
  {R : Type*} [NonUnitalCommRing R] (h : Reduced π F)
  (C : PairChart (F i) (F j) R)

include h C

theorem chart_torsion (x : R) : IsOfFinAddOrder x :=
  (C.pi_left_torsion (fun a ha => (h.torsion i a ha).1) x).1

theorem cover {D : NonUnitalSubring R} (hd : D ≤ pRing R p)
    {x y : R} (hx : x ∈ D) (hy : y ∈ D) :
    ∃ X Y : Subgroup G, X ≤ F i ∧ Y ≤ F j ∧ Finite X ∧ Finite Y ∧ Swap X Y ∧
      (C.a x : G) ∈ X ∧ (C.b y : G) ∈ Y ∧
      (∀ u ∈ X, PairKer {p} (F i) (F j) u ∧ ∃ z ∈ D, (C.a z : G) = u) ∧
      (∀ v ∈ Y, PairKer {p} (F j) (F i) v ∧ ∃ z ∈ D, (C.b z : G) = v) := by
  have ha : ∀ a ∈ F i, IsOfFinOrder a := fun a ha => (h.torsion i a ha).1
  have hb : ∀ b ∈ F j, IsOfFinOrder b := fun b hb => (h.torsion j b hb).1
  obtain ⟨X,Y,hXA,hYB,hX,hY,hs,hx',hy',hL,hR⟩ := C.matched_cover (p := p) D
    (fun z _ => chart_torsion h C z)
    (fun z hz => (C.pi_left_iff ha z).mpr (hd hz))
    (fun z hz => (C.pi_right_iff hb z).mpr (hd hz)) hx hy
  refine ⟨X,Y,hXA,hYB,hX,hY,hs,hx',hy',?_,?_⟩
  · intro u hu
    obtain ⟨hp,z,hz,rfl⟩ := hL u hu
    exact ⟨C.lift_ker ha hp,z,hz,rfl⟩
  · intro v hv
    obtain ⟨hp,z,hz,rfl⟩ := hR v hv
    refine ⟨⟨(C.b z).property,hp,?_⟩,z,hz,rfl⟩
    intro a ha'
    rw [← commutatorElement_inv]
    apply PiElem.inv
    apply (C.comm_pi_iff ⟨a,ha'⟩ (C.b z)).mpr
    rw [C.comm_lift_right]
    exact ((mem_pRing.mp (hd hz)).map _).neg

end K914.Average
