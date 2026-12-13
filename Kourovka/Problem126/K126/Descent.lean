import K126.Base

/-! Factoring out the core. All hypotheses concern elements upstairs. -/
set_option autoImplicit false
open scoped Pointwise
open Subgroup
noncomputable section
namespace K126

def Counterexample : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Group.FG G) (H : Subgroup G),
    IsPGroup 7 H ∧ H.normalCore = ⊥ ∧
    (∀ X : Subgroup G, (H : Set G) * (X : Set G) = (X : Set G) * (H : Set G)) ∧
    ¬ IsPGroup 7 (G ⧸ Subgroup.centralizer (Subgroup.normalClosure (H : Set G) : Set G))

theorem descend (H : Subgroup F)
    (hseven : ∀ x ∈ H, x ^ 7 ∈ H.normalCore)
    (hperm : ∀ X : Subgroup F, (H : Set F) * (X : Set F) = (X : Set F) * (H : Set F))
    (hw : ∃ y ∈ H, ∃ u : F, ∀ i : ℕ,
      b ^ (7 ^ i) * (u * y * u⁻¹) * (b ^ (7 ^ i))⁻¹ * (u * y * u⁻¹)⁻¹ ∉ H) :
    Counterexample := by
  let G := F ⧸ H.normalCore
  let q : F →* G := QuotientGroup.mk' H.normalCore
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hker : q.ker = H.normalCore := QuotientGroup.ker_mk' _
  let J := H.map q
  refine ⟨G, inferInstance, inferInstance, J, ?_, ?_, ?_, ?_⟩
  · intro g
    obtain ⟨x, hx, he⟩ := Subgroup.mem_map.mp g.property
    refine ⟨1, Subtype.ext ?_⟩
    change (g.val : G) ^ (7 ^ (1 : ℕ)) = (1 : G)
    rw [← he, pow_one, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hseven x hx)
  · have ht : J.normalCore.comap q ≤ H.normalCore := by
      apply normal_le_normalCore.mpr
      have hsub : J.normalCore.comap q ≤ J.comap q := fun _ h => J.normalCore_le h
      have hJ : J.comap q = H := comap_map_eq_self (by rw [hker]; exact H.normalCore_le)
      exact hsub.trans hJ.le
    refine eq_bot_iff.mpr ?_
    intro y hy
    obtain ⟨x, rfl⟩ := sur y
    change q x = 1
    exact (QuotientGroup.eq_one_iff _).mpr (ht (show x ∈ J.normalCore.comap q from hy))
  · intro X
    have e := congrArg (fun s : Set F => q '' s) (hperm (X.comap q))
    rw [Set.image_mul, Set.image_mul, ← Subgroup.coe_map, ← Subgroup.coe_map,
      map_comap_eq_self_of_surjective sur] at e
    exact e
  · intro h
    obtain ⟨y, hy, u, bad⟩ := hw
    let C : Subgroup G := normalClosure (J : Set G)
    have hy' : q y ∈ C := subset_normalClosure (s := (J : Set G)) (mem_map.mpr ⟨y, hy, rfl⟩)
    have hz : q (u * y * u⁻¹) ∈ C := by
      rw [map_mul, map_mul, map_inv]
      exact Subgroup.Normal.conj_mem _ hy' _
    let Z := centralizer (C : Set G)
    obtain ⟨i, hi⟩ := h (QuotientGroup.mk' Z (q b))
    rw [← map_pow, ← map_pow] at hi
    have hc : q (b ^ (7 ^ i)) ∈ Z := (QuotientGroup.eq_one_iff _).mp hi
    have comm := Subgroup.mem_centralizer_iff.mp hc _ hz
    apply bad i
    apply H.normalCore_le
    apply (QuotientGroup.eq_one_iff _).mp
    change q _ = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← comm]
    group

end K126
