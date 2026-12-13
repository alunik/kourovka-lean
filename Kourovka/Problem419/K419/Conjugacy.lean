import K419.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Zorn

/-! Maximal locally soluble subgroups and Baer's conjugacy condition. -/
namespace K419

variable {G : Type*} [Group G]

/-- A finitely generated group embedding in a locally soluble group is soluble. -/
private theorem soluble_of_embedding {X : Type*} [Group X] [Group.FG X] (h : LS G)
    (f : X →* G) (hf : Function.Injective f) : Group.IsSolvable X := by
  have := h f.range inferInstance
  exact Group.isSolvable_of_isSolvable_injective (f := f.rangeRestrict)
    (MonoidHom.rangeRestrict_injective_iff.mpr hf)

/-- A finite set of generators in a nonempty chain union lies in one member. -/
private theorem ls_chain_union {c : Set (Subgroup G)} (hne : c.Nonempty)
    (hc : IsChain (· ≤ ·) c) (hls : ∀ U ∈ c, LS U) : LS ↥(sSup c) := by
  intro K hK
  let f : K →* G := (sSup c).subtype.comp K.subtype
  have hf : Function.Injective f := (sSup c).subtype_injective.comp K.subtype_injective
  obtain ⟨S, hS⟩ := Subgroup.exists_of_isMulFG f.range
  have hle : f.range ≤ sSup c := by
    rintro _ ⟨x, rfl⟩
    exact x.val.property
  have hsub : (S : Set G) ⊆ ⋃ U ∈ c, (U : Set G) := by
    intro x hx
    have hx' : x ∈ Subgroup.closure (S : Set G) := Subgroup.subset_closure hx
    rw [hS] at hx'
    obtain ⟨U, hU, hxU⟩ := (Subgroup.mem_sSup_of_directedOn hne hc.directedOn).mp (hle hx')
    exact Set.mem_iUnion₂.mpr ⟨U, hU, hxU⟩
  obtain ⟨U, hU, hSU⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
    (f := fun H : Subgroup G => (H : Set G)) hne hc.directedOn hsub
  have hR : f.range ≤ U := hS ▸ (Subgroup.closure_le U).mpr hSU
  have hmem : ∀ x, f x ∈ U := fun x => hR ⟨x, rfl⟩
  exact soluble_of_embedding (hls U hU) (f.codRestrict U hmem)
    ((f.injective_codRestrict U hmem).mpr hf)

/-- Every locally soluble subgroup extends to a maximal one. -/
theorem exists_mls_ge (H : Subgroup G) (hH : LS H) : ∃ U : Subgroup G, H ≤ U ∧ MLS U := by
  have hu : ∀ c ⊆ {U : Subgroup G | LS U}, IsChain (· ≤ ·) c →
      ∀ y ∈ c, ∃ U ∈ {V : Subgroup G | LS V}, ∀ z ∈ c, z ≤ U := by
    intro c hls hc y hy
    exact ⟨sSup c, ls_chain_union ⟨y, hy⟩ hc (fun _ h => hls h), fun _ hz => le_sSup hz⟩
  obtain ⟨U, hHU, hU, hmax⟩ := zorn_le_nonempty₀ _ hu H hH
  exact ⟨U, hHU, hU, fun _ hle hs => hmax hs hle⟩

private theorem exists_mls_mem (x : G) : ∃ U : Subgroup G, x ∈ U ∧ MLS U := by
  obtain ⟨U, hle, hu⟩ := exists_mls_ge (Subgroup.zpowers x) (fun _ _ => inferInstance)
  exact ⟨U, hle (Subgroup.mem_zpowers x), hu⟩

theorem exists_mls (G : Type*) [Group G] : ∃ U : Subgroup G, MLS U := by
  obtain ⟨U, _, hu⟩ := exists_mls_mem (1 : G)
  exact ⟨U, hu⟩

/-! A finite group cannot be covered by conjugates of a proper subgroup.
The map sending each element to its product with the inverse of its coset
representative has image the union of the conjugates. Every representative
maps to one, so surjectivity in a finite group forces a single coset. -/

private theorem mem_of_conjugate_cover {F : Type*} [Group F] [Finite F] (L : Subgroup F)
    (hc : ∀ x : F, ∃ g y : F, y ∈ L ∧ g * y * g⁻¹ = x) (x : F) : x ∈ L := by
  let d : F → F := fun t => t * (QuotientGroup.mk t : F ⧸ L).out⁻¹
  have hsurj : Function.Surjective d := by
    intro z
    obtain ⟨g, y, hy, rfl⟩ := hc z
    obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul L g
    refine ⟨g * (y * j.val), ?_⟩
    unfold d
    rw [QuotientGroup.mk_mul_of_mem g (L.mul_mem hy j.property), hj, mul_inv_rev]
    simp only [mul_assoc, mul_inv_cancel_left]
  have hinj := Finite.injective_iff_surjective.mpr hsurj
  have hone (q : F ⧸ L) : d q.out = 1 := by
    unfold d
    rw [QuotientGroup.out_eq', mul_inv_cancel]
  have hall (a b : F ⧸ L) : a = b := by
    have h := hinj ((hone a).trans (hone b).symm)
    simpa only [QuotientGroup.out_eq'] using congrArg (QuotientGroup.mk : F → F ⧸ L) h
  simpa only [inv_one, one_mul] using
    QuotientGroup.eq.mp (hall (QuotientGroup.mk 1) (QuotientGroup.mk x))

private theorem finite_image_of_ls (h : LS G) {F : Type*} [Group F] [Finite F]
    (f : G →* F) (hf : Function.Surjective f) : Group.IsSolvable F := by
  let A := Subgroup.closure (Set.range (Function.surjInv hf))
  have := h A (by unfold A; infer_instance)
  apply Group.isSolvable_of_surjective (f := f.comp A.subtype)
  intro x
  exact ⟨⟨Function.surjInv hf x, Subgroup.subset_closure (Set.mem_range_self x)⟩,
    Function.surjInv_eq hf x⟩

/-- Under conjugacy every finite quotient is soluble, even without local finiteness. -/
theorem finite_image_of_conj (h : ConjCondition G) {F : Type*} [Group F] [Finite F]
    (f : G →* F) (hf : Function.Surjective f) : Group.IsSolvable F := by
  obtain ⟨U, hu⟩ := exists_mls G
  let p := f.comp U.subtype
  apply finite_image_of_ls hu.1 p
  suffices hc : ∀ z : F, ∃ g y : F, y ∈ p.range ∧ g * y * g⁻¹ = z from
    fun z => mem_of_conjugate_cover p.range hc z
  intro z
  obtain ⟨x, rfl⟩ := hf z
  obtain ⟨V, hx, hv⟩ := exists_mls_mem x
  obtain ⟨g, hg⟩ := h U V hu hv
  rw [← hg] at hx
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  refine ⟨f g, f y, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv]

/-- Finitely many separating quotients suffice for a finite subgroup. -/
private theorem finite_subgroup_of_conj [Group.ResiduallyFinite G] (h : ConjCondition G)
    (K : Subgroup G) [Finite K] : Group.IsSolvable K := by
  let T := {x : K // x.val ≠ 1}
  have sep (x : T) := Group.exists_finiteIndexNormalSubgroup_notMem x.val.val x.property
  let n : T → Subgroup G := fun x => (sep x).choose.toSubgroup
  let N := ⨅ x : T, n x
  have : N.Normal := Subgroup.normal_iInf_normal (a := n) fun _ => inferInstance
  have : N.FiniteIndex := Subgroup.finiteIndex_iInf (f := n) fun _ => inferInstance
  have := finite_image_of_conj h (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  apply Group.isSolvable_of_isSolvable_injective (f := (QuotientGroup.mk' N).comp K.subtype)
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  have hxN : x.val ∈ N := (QuotientGroup.eq_one_iff x.val).mp hx
  apply Subtype.ext
  by_contra hne
  let t : T := ⟨x, hne⟩
  exact (sep t).choose_spec ((iInf_le n t) hxN)

/-- In residually finite locally finite groups the conjugacy condition
is equivalent to local solubility. -/
theorem conj_iff_ls [Group.ResiduallyFinite G] (h : LF G) : ConjCondition G ↔ LS G := by
  constructor
  · intro hc K hK
    have := h K hK
    exact finite_subgroup_of_conj hc K
  · intro hs U V hu hv
    have ht : LS ↥(⊤ : Subgroup G) := by
      intro K hK
      exact soluble_of_embedding hs ((⊤ : Subgroup G).subtype.comp K.subtype)
        ((⊤ : Subgroup G).subtype_injective.comp K.subtype_injective)
    have hU : U = ⊤ := top_unique (hu.2 ⊤ le_top ht)
    have hV : V = ⊤ := top_unique (hv.2 ⊤ le_top ht)
    rw [hU, hV]
    exact ⟨1, Subgroup.map_top_of_surjective _ (MulAut.conj (1 : G)).surjective⟩

end K419
