import Kourovka886.Engel

open Set Topology
open scoped Pointwise
namespace Charin

variable {G : Type*} [Group G]

/-- Two pairs equal modulo the core of U in K have equal Engel values modulo that core. -/
private theorem eng_lifts {K U : Subgroup G} {x y u v : G}
    (hx : x ∈ K) (hy : y ∈ K) (hu : u ∈ K) (hv : v ∈ K)
    (hux : ∀ a ∈ K, a * (u * x⁻¹) * a⁻¹ ∈ U)
    (hvy : ∀ a ∈ K, a * (v * y⁻¹) * a⁻¹ ∈ U) (n : ℕ) :
    eng n u v * (eng n x y)⁻¹ ∈ U := by
  let E := (U.subgroupOf K).normalCore
  let q := QuotientGroup.mk' E
  have hxq : q ⟨u, hu⟩ = q ⟨x, hx⟩ := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    rw [div_eq_mul_inv]
    exact fun a => hux a a.property
  have hyq : q ⟨v, hv⟩ = q ⟨y, hy⟩ := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    rw [div_eq_mul_inv]
    exact fun a => hvy a a.property
  have hq : q (eng n ⟨u, hu⟩ ⟨v, hv⟩) = q (eng n ⟨x, hx⟩ ⟨y, hy⟩) := by
    rw [eng_map, eng_map, hxq, hyq]
  have h := QuotientGroup.eq_iff_div_mem.mp hq
  rw [div_eq_mul_inv] at h
  have hh := (U.subgroupOf K).normalCore_le h
  change K.subtype (eng n ⟨u, hu⟩ ⟨v, hv⟩ * (eng n ⟨x, hx⟩ ⟨y, hy⟩)⁻¹) ∈ U at hh
  rw [map_mul, map_inv, eng_map, eng_map] at hh
  exact hh

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Transfer a bound on Engel values from one open subgroup to the whole group. -/
theorem transfer [T2Space G] [LocallyCompactSpace G]
    (nc : ¬ IsCompact (Set.univ : Set G)) (sep : Separates G)
    (dd : Dense {x : G | ∃ K : Subgroup G, Good K ∧ x ∈ ⁅K,K⁆})
    {n : ℕ} {V U N : Subgroup G} (hv : IsOpen (V : Set G)) (hu : IsOpen (U : Set G))
    (hN : Good N) (hle : N ≤ U) (he : ∀ x ∈ V, ∀ y ∈ V, eng n x y ∈ N) :
    ∀ x y : G, eng n x y ∈ U := by
  have local_bound (K : Subgroup G) (hK : Good K) (x y : G)
      (hx : x ∈ ⁅K,K⁆) (hy : y ∈ ⁅K,K⁆) : eng n x y ∈ U := by
    obtain ⟨C, hc, out⟩ := sep K (V ⊓ U) hK (hv.inter hu)
    obtain ⟨g, hg⟩ : ∃ g, g ∉ C := by
      by_contra! h
      exact nc (Set.eq_univ_of_forall h ▸ hc)
    obtain ⟨u, hku, hgu, hux⟩ := out g hg x hx
    obtain ⟨v, hkv, hgv, hvy⟩ := out g hg y hy
    have hm : MulAut.conj g (eng n u v) ∈ N := by
      change (MulAut.conj g).toMonoidHom (eng n u v) ∈ N
      rw [eng_map]
      exact he _ hgu.1 _ hgv.1
    have huv : eng n u v ∈ U := by
      apply hle
      simpa [mul_assoc] using hN.1.conj_mem _ hm g⁻¹
    have diff := eng_lifts (U := U) (K.commutator_le_self hx) (K.commutator_le_self hy)
      hku hkv (fun a ha => (hux a ha).2) (fun a ha => (hvy a ha).2) n
    exact U.inv_mem_iff.mp ((U.mul_mem_cancel_left huv).mp diff)
  intro x y
  refine closure_minimal ?_ ((U.isClosed_of_isOpen hu).preimage (eng_cont n)) (dd.prod dd (x, y))
  rintro ⟨a,b⟩ ⟨⟨K,hK,ha⟩,⟨L,hL,hb⟩⟩
  exact local_bound (K ⊔ L) (hK.sup hL) a b
    (Subgroup.commutator_mono le_sup_left le_sup_left ha)
    (Subgroup.commutator_mono le_sup_right le_sup_right hb)

end Charin
