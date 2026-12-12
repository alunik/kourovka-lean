import Kourovka859.Engel

open Set Topology
open scoped Pointwise commutatorElement
namespace Protasov
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- All translates needed to send a compact set into an open set can be taken
in one compact normal subgroup. -/
theorem shift_into (rd : Dense (Rad G)) {O : Set (G × G)} (ho : IsOpen O)
    (hne : O.Nonempty) {S : Set (G × G)} (hs : IsCompact S) :
    ∃ N : Subgroup G, Good N ∧ ∀ p ∈ S, ∃ a ∈ N, ∃ b ∈ N, (a * p.1, b * p.2) ∈ O := by
  let I := ↥(Rad G ×ˢ Rad G)
  let F (i : I) : Set (G × G) := (fun p => i.val * p) ⁻¹' O
  have cover : S ⊆ ⋃ i, F i := by
    intro p _
    obtain ⟨z,hz⟩ := hne
    have hu : ((fun w => w * p) ⁻¹' O).Nonempty :=
      ⟨z * p⁻¹, by simpa [mem_preimage] using hz⟩
    obtain ⟨w,hw,hd⟩ := (rd.prod rd).inter_open_nonempty _
      (ho.preimage (continuous_id.mul continuous_const)) hu
    exact mem_iUnion.mpr ⟨⟨w,hd⟩,hw⟩
  obtain ⟨s,hsub⟩ := hs.elim_finite_subcover F
    (fun i => ho.preimage (continuous_const.mul continuous_id)) cover
  have two : ∀ i : I, ∃ K : Subgroup G, Good K ∧ i.val.1 ∈ K ∧ i.val.2 ∈ K := by
    intro i
    obtain ⟨K,kn,kc,hk⟩ := i.property.1
    obtain ⟨L,ln,lc,hl⟩ := i.property.2
    exact ⟨K ⊔ L, Good.sup ⟨kn,kc⟩ ⟨ln,lc⟩, (show K ≤ K ⊔ L from le_sup_left) hk, (show L ≤ K ⊔ L from le_sup_right) hl⟩
  choose f hf using two
  obtain ⟨N,hn,hb⟩ := finite_good_bound s f (fun i => (hf i).1)
  refine ⟨N,hn,fun p hp => ?_⟩
  obtain ⟨i, hmem⟩ := mem_iUnion.mp (hsub hp)
  obtain ⟨hi, h⟩ := mem_iUnion.mp hmem
  exact ⟨i.val.1,hb i hi (hf i).2.1,i.val.2,hb i hi (hf i).2.2,h⟩

variable [T2Space G] [LocallyCompactSpace G]

/-- The Baire argument produces bounded Engel values on any compact set. -/
theorem eng_compact (ln : LocalNil G) (rd : Dense (Rad G)) (V : Subgroup G)
    (hv : IsCompact (V : Set G)) :
    ∃ n : ℕ, 0 < n ∧ ∃ N : Subgroup G, Good N ∧ ∀ x ∈ V, ∀ y ∈ V, eng n x y ∈ N := by
  obtain ⟨n,hn,O,ho,hne,he⟩ := eng_open ln
  obtain ⟨N,hN,hs⟩ := shift_into rd ho hne (hv.prod hv)
  have := hN.1
  refine ⟨n,hn,N,hN,fun x hx y hy => ?_⟩
  obtain ⟨a,ha,b,hb,ht⟩ := hs (x,y) ⟨hx,hy⟩
  have e : eng n (a*x) (b*y) = 1 := he _ ht
  have eq := congrArg (QuotientGroup.mk' N) e
  have ea : QuotientGroup.mk' N a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
  have eb : QuotientGroup.mk' N b = 1 := (QuotientGroup.eq_one_iff b).mpr hb
  rw [eng_map, map_mul, map_mul, ea, eb, one_mul, one_mul, ← eng_map, map_one] at eq
  exact (QuotientGroup.eq_one_iff _).mp eq

end Protasov
