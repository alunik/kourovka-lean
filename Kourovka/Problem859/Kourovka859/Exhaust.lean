import Kourovka859.Baire

open Set Topology
open scoped Pointwise
namespace Protasov

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- Every compact set is contained in some compact open subgroup. -/
theorem compactExhaust (rd : Dense (Rad G)) : Exhaust G := by
  intro S hS
  obtain ⟨R,hR,hr⟩ := exists_compact_mem_nhds (1 : G)
  let A := R ∪ S
  let V := A ∪ A⁻¹
  have hA : IsCompact A := hR.union hS
  have hV : IsCompact V := hA.union hA.inv
  have hn : V ∈ 𝓝 (1 : G) := Filter.mem_of_superset hr fun _ hx => Or.inl (Or.inl hx)
  have hi : (1 : G) ∈ interior V := mem_interior_iff_mem_nhds.mpr hn
  have hs : ∀ y ∈ V, y⁻¹ ∈ V := by
    intro y hy
    rcases hy with hy | hy
    · exact Or.inr (inv_mem_inv.mpr hy)
    · exact Or.inl (mem_inv.mp hy)

  obtain ⟨K,hK,hshift⟩ := shift_into rd (isOpen_interior.prod isOpen_interior)
    ⟨(1,1),hi,hi⟩ ((hV.mul hV).prod (hV.mul hV))
  have hvv : V * V ⊆ (K : Set G) * V := by
    intro z hz
    obtain ⟨a,ha,_,_,hin⟩ := hshift (z,z) ⟨hz,hz⟩
    exact mem_mul.mpr ⟨a⁻¹,K.inv_mem ha,a*z,interior_subset hin.1,inv_mul_cancel_left _ _⟩
  have hstep : ∀ x ∈ (K : Set G) * V, ∀ y ∈ V, x*y ∈ (K : Set G) * V := by
    intro x hx y hy
    obtain ⟨k,hk,v,hv,rfl⟩ := mem_mul.mp hx
    obtain ⟨l,hl,w,hw,e⟩ := mem_mul.mp (hvv (mem_mul.mpr ⟨v,hv,y,hy,rfl⟩))
    exact mem_mul.mpr ⟨k*l,K.mul_mem hk hl,w,hw,by rw [mul_assoc, e, mul_assoc]⟩
  let U := Subgroup.closure V
  have hu : IsOpen (U : Set G) := U.isOpen_of_mem_nhds
    (Filter.mem_of_superset hn (show V ⊆ (U : Set G) from Subgroup.subset_closure))
  refine ⟨U,hu,(hK.2.mul hV).of_isClosed_subset (U.isClosed_of_isOpen hu) ?_,
    fun _ hx => Subgroup.subset_closure (Or.inl (Or.inr hx) : _ ∈ V)⟩
  intro x hx
  exact Subgroup.closure_induction_right (s := V) (p := fun z _ => z ∈ (K : Set G) * V)
    (mem_mul.mpr ⟨1,K.one_mem,1,interior_subset hi,one_mul _⟩)
    (fun z _ y hy hz => hstep z hz y hy)
    (fun z _ y hy hz => hstep z hz _ (hs y hy)) hx


omit [LocallyCompactSpace G] in
theorem perf_of_exhaust (sm : Small G) (no : NoOpen G) (ex : Exhaust G) : Perf G := by
  by_contra hp
  let D := (commutator G).topologicalClosure
  have hne : D ≠ ⊤ := fun h => hp (D.eq_top_iff'.mp h)
  have hc := sm D (Subgroup.is_normal_topologicalClosure _) (Subgroup.isClosed_topologicalClosure _) hne
  obtain ⟨U,ho,hk,hle⟩ := ex D hc
  exact no ⟨U,Subgroup.Normal.of_commutator_le G
    ((commutator G).le_topologicalClosure.trans (show D ≤ U from hle)),ho,hk⟩

end Protasov
