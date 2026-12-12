import Kourovka1751.Base

noncomputable section
open Filter Topology Set Cardinal
open scoped Pointwise
universe u
namespace K1751
variable {G : Type u} [Group G] [TopologicalSpace G]

omit [TopologicalSpace G] in
theorem closure_small {s : Set G} (hu : ℵ₀ < #G) (hs : #s < #G) :
    #(Subgroup.closure s) < #G := by
  have hi : #(s⁻¹ : Set G) < #G := by
    rw [← Set.image_inv_eq_inv]
    exact Cardinal.mk_image_le.trans_lt hs
  have hm : #(s ∪ s⁻¹ : Set G) < #G := (mk_union_le _ _).trans_lt (add_lt_of_lt hu.le hs hi)
  change #((Subgroup.closure s).toSubmonoid : Set G) < #G
  rw [Subgroup.closure_toSubmonoid, Submonoid.closure_eq_mrange]
  change #(Set.range (FreeMonoid.lift ((↑) : (s ∪ s⁻¹ : Set G) → G))) < #G
  refine mk_range_le.trans_lt ?_
  change #(List (s ∪ s⁻¹ : Set G)) < #G
  exact (mk_list_le_max _).trans_lt (max_lt hu hm)

def LocalBase (B : Subgroup G) : Prop :=
  ∀ H : Subgroup G, #H < #G → ∀ᶠ x in 𝓝 (1 : G), x ∈ H → x ∈ B

section
variable {I : Type u} [LinearOrder I] [WellFoundedLT I] [OrderBot I]
  {B : Subgroup G}

theorem ranks_of_chain (H : I → Subgroup G) (hm : Monotone H)
    (hex : ∀ x : G, ∃ i : I, x ∈ H i) (hb : H ⊥ = B)
    (hs : ∀ i, #(H i) < #G) (loc : LocalBase B) :
    Nonempty (Ranks G I B) := by
  let r := fun x : G => wellFounded_lt.min {i : I | x ∈ H i} (hex x)
  have rr : ∀ (x : G) (i : I), r x ≤ i ↔ x ∈ H i := by
    intro x i
    constructor
    · intro hi
      exact hm hi (wellFounded_lt.min_mem {j : I | x ∈ H j} (hex x))
    · intro hi
      exact le_of_not_gt (wellFounded_lt.not_lt_min {j : I | x ∈ H j} hi)
  refine ⟨⟨r, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    rw [← le_bot_iff, rr, hb]
  · intro x
    apply le_antisymm
    · rw [rr, inv_mem_iff, ← rr]
    · rw [rr, ← inv_mem_iff, ← rr]
  · intro x y
    exact (rr _ _).mpr ((H _).mul_mem ((rr _ _).mp (le_max_left _ _))
      ((rr _ _).mp (le_max_right _ _)))
  · intro i
    simp only [rr]
    exact loc _ (hs i)

theorem ranks_of_enum (hu : ℵ₀ < #G) (e : I ≃ G) (he : e ⊥ = 1)
    (hi : ∀ i : I, #(Iic i) < #G) (hc : (B : Set G).Countable) (loc : LocalBase B) :
    Nonempty (Ranks G I B) := by
  let H : I → Subgroup G := fun i => Subgroup.closure ((B : Set G) ∪ e '' (Iic i))
  refine ranks_of_chain H ?_ ?_ ?_ ?_ loc
  · intro i j hij
    exact Subgroup.closure_mono (Set.union_subset_union_right _ (Set.image_mono (Iic_subset_Iic.mpr hij)))
  · intro x
    exact ⟨e.symm x, Subgroup.subset_closure (Or.inr ⟨e.symm x, le_rfl, e.apply_symm_apply _⟩)⟩
  · apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      rintro x (hx | ⟨i, hi', rfl⟩)
      · exact hx
      · rw [le_bot_iff.mp hi', he]
        exact B.one_mem
    · intro x hx
      exact Subgroup.subset_closure (Or.inl hx)
  · intro i
    exact closure_small hu ((mk_union_le _ _).trans_lt (add_lt_of_lt hu.le
      ((mk_le_aleph0_iff.mpr hc.to_subtype).trans_lt hu) (mk_image_le.trans_lt (hi i))))
end

theorem rank_model {B : Subgroup G} (hu : ℵ₀ < #G)
    (hc : (B : Set G).Countable) (loc : LocalBase B) :
    ∃ (I : Type u) (_ : LinearOrder I) (_ : OrderBot I) (_ : WellFoundedLT I),
      Nonempty (Ranks G I B) := by
  classical
  let I := (#G).ord.ToType
  have he : #I = #G := mk_ord_toType _
  obtain ⟨e⟩ := Cardinal.eq.mp he
  let bot : I := wellFounded_lt.min univ ⟨e.symm 1, mem_univ _⟩
  let : Bot I := ⟨bot⟩
  let : OrderBot I := ⟨fun i => le_of_not_gt
    (wellFounded_lt.not_lt_min (univ : Set I) (mem_univ i))⟩
  let f := e.trans (Equiv.swap (e ⊥) 1)
  have hf : f ⊥ = 1 := Equiv.swap_apply_left _ _
  have hi : ∀ i : I, #(Iic i) < #G := by
    intro i
    apply lt_of_lt_of_eq _ he
    exact mk_Iic_lt i (by rw [he]; exact (Ordinal.type_toType _).symm) (he.symm ▸ hu.le)
  exact ⟨I, inferInstance, inferInstance, inferInstance, ranks_of_enum hu f hf hi hc loc⟩

end K1751
