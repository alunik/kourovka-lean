import K1810.VertexAct

set_option autoImplicit false
open Subgroup
namespace K1810
variable {G : Type} [Group G] {B I J K : Subgroup G}

def stabilizes (D : Set (Subgroup G)) : Subgroup G where
  carrier := {g | ∀ A, act g A ∈ D ↔ A ∈ D}
  one_mem' := by intro A; simp
  mul_mem' := by
    intro x y hx hy A
    rw [act_mul, hx, hy]
  inv_mem' := by
    intro x hx A
    rw [← hx (act x⁻¹ A), ← act_mul, mul_inv_cancel, act_one]

def onD (D : Set (Subgroup G)) : stabilizes D →* Equiv.Perm D where
  toFun g :=
    { toFun := fun A => ⟨act g.val A, (g.property A).mpr A.property⟩
      invFun := fun A => ⟨act g.val⁻¹ A, ((g⁻¹).property A).mpr A.property⟩
      left_inv := fun A => Subtype.ext (act_inv g.val A.val)
      right_inv := fun A => Subtype.ext (by change act g.val (act g.val⁻¹ A.val) = A.val; rw [← act_mul, mul_inv_cancel, act_one]) }
  map_one' := by ext1 A; exact Subtype.ext (act_one _)
  map_mul' g h := by ext1 A; exact Subtype.ext (act_mul ..)

theorem le_orb_stab (I B : Subgroup G) : I ≤ stabilizes (orb I B) := by
  intro x hx A
  constructor
  · intro ha
    exact orb_trans ha ⟨x⁻¹, I.inv_mem hx, act_inv ..⟩
  · intro ha
    exact orb_trans ha ⟨x,hx,rfl⟩

theorem Partner.subset_stab (h : Partner B I J) : J ≤ stabilizes (orb I B) := by
  rw [h.1]; exact le_orb_stab J B

theorem partner_agree (hJ : Partner B I J) (hK : Partner B I K)
    (j : G) (hj : j ∈ J) : ∃ k ∈ K, ∀ A ∈ orb I B, act j A = act k A := by
  have H : act j B ∈ orb K B := by rw [← hK.1, hJ.1]; exact ⟨j,hj,rfl⟩
  obtain ⟨k,hk,h⟩ := H
  refine ⟨k,hk,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  rw [← hJ.2 B (orb_self ..) i hi j hj, ← h, hK.2 B (orb_self ..) i hi k hk]

theorem partner_le (hJ : Partner B I J) (hK : Partner B I K) :
    (J.subgroupOf (stabilizes (orb I B))).map (onD _) ≤
    (K.subgroupOf (stabilizes (orb I B))).map (onD _) := by
  rintro _ ⟨j,hj,rfl⟩
  obtain ⟨k,hk,h⟩ := partner_agree hJ hK j hj
  refine ⟨⟨k,hK.subset_stab hk⟩,hk,?_⟩
  apply Equiv.ext
  intro A
  exact Subtype.ext (h A A.property).symm

theorem partner_ntriv (hJ : Partner B I J) (hm : Moves I B) :
    (J.subgroupOf (stabilizes (orb I B))).map (onD _) ≠ ⊥ := by
  intro he
  obtain ⟨i,hi,hne⟩ := hm
  have h : act i B ∈ orb J B := by rw [← hJ.1]; exact ⟨i,hi,rfl⟩
  obtain ⟨j,hj,hji⟩ := h
  let j' : stabilizes (orb I B) := ⟨j,hJ.subset_stab hj⟩
  have h1 : onD _ j' = 1 := ((Subgroup.map_eq_bot_iff _).mp he) (show j' ∈ J.subgroupOf _ from hj)
  apply hne
  rw [← hji]
  exact congrArg Subtype.val (DFunLike.congr_fun h1 ⟨B,orb_self ..⟩)

theorem Partner.ne (hJ : Partner B I J) (hv : Vert I) (hm : Moves I B) : I ≠ J := by
  rintro rfl
  let D := orb I B
  let S := stabilizes D
  let A := I.subgroupOf S
  have ha : A.map S.subtype = I := by
    rw [subgroupOf_map_subtype, inf_of_le_left (le_orb_stab I B)]
  have hp : ⁅A,A⁆ = A := by
    apply (map_subtype_inj (H := S)).mp
    rw [map_commutator, ha, hv.2.2.1]
  apply partner_ntriv hJ hm
  change A.map (onD D) = ⊥
  rw [← hp, map_commutator, commutator_eq_bot_iff_le_centralizer]
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  apply Equiv.ext
  intro C
  exact Subtype.ext (hJ.2 C C.property i hi j hj).symm
theorem partner_unique [Finite G] (hj : Vert J) (hk : Vert K) (hm : Moves I B)
    (hJ : Partner B I J) (hK : Partner B I K) : J = K := by
  let S := stabilizes (orb I B)
  have sj : J ≤ S.subtype.range := by rw [range_subtype]; exact hJ.subset_stab
  have sk : K ≤ S.subtype.range := by rw [range_subtype]; exact hK.subset_stab
  have hj' := hj.comap_of_injective S.subtype S.subtype_injective sj
  have hk' := hk.comap_of_injective S.subtype S.subtype_injective sk
  have hh := hj'.map_inj hk' (onD (orb I B)) (partner_ntriv hJ hm)
    (le_antisymm (partner_le hJ hK) (partner_le hK hJ))
  calc
    J = (J.comap S.subtype).map S.subtype := (map_comap_eq_self sj).symm
    _ = (K.comap S.subtype).map S.subtype := by rw [hh]
    _ = K := map_comap_eq_self sk

end K1810
