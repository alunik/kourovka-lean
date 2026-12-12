import Kourovka1489.AdjacentCore

/-!
# The second lower central factor for a group with abelianization of order p²

For x nonzero in the abelianization, divide out by its bracket image in
the second layer. The resulting group is cyclic modulo its center and
therefore abelian. This proves surjectivity of the chosen bracket.
-/

namespace Kourovka1489.Adjacent

open Subgroup
open scoped commutatorElement

universe u

variable (G : Type u) [Group G] [Finite G] {p : ℕ}

theorem index_le_prime (hp : p.Prime) (hg : IsPGroup p G) (h0 : width G p 0 = 2)
    (K : Subgroup G) (hle : gamma G 1 < K) : K.index ≤ p := by
  have hstep := Power.subgroup_step hp hg hle
  have hcard := Subgroup.relIndex_mul_card (gamma G 1) K
  rw [inf_eq_left.mpr hle.le] at hcard
  rw [← hcard, mul_comm] at hstep
  have hi := Nat.le_of_mul_le_mul_right hstep Nat.card_pos
  have he : (gamma G 1).index = p^2 := by
    rw [← Subgroup.relIndex_top_right, ← h0]
    exact next_index G hp hg 0
  apply Nat.le_of_mul_le_mul_left _ hp.pos
  calc
    _ ≤ (gamma G 1).relIndex K * K.index := Nat.mul_le_mul_right _ hi
    _ = (gamma G 1).index := Subgroup.relIndex_mul_index hle.le
    _ = p*p := he.trans (pow_two p)

/-- A single bracket with a nontrivial abelianization representative generates
the entire second layer. -/
theorem bracket_onto_second (hp : p.Prime) (hg : IsPGroup p G) (h0 : width G p 0 = 2)
    {x : G} (hx : x ∉ gamma G 1) :
    Function.Surjective (layerBracket G (i := 0) (x := x) (mem_top _)) := by
  let f := layerBracket G (i := 0) (x := x) (mem_top _)
  let q := QuotientGroup.mk' (gamma G 2)
  let R := f.range.map (layer G 1).subtype
  have hR : R ≤ Subgroup.center («prefix» G 2) :=
    (Subgroup.map_subtype_le _).trans (layer_central G 1)
  let : R.Normal := Subgroup.normal_of_le_center hR
  let N := R.comap q
  let r := QuotientGroup.mk' N
  let C := (Subgroup.center (G ⧸ N)).comap r
  have hc (z : G) : z ∈ C ↔ ∀ y : G, ⁅z,y⁆ ∈ N := by
    change r z ∈ Subgroup.center (G ⧸ N) ↔ _
    rw [Subgroup.mem_center_iff]
    constructor
    · intro h y
      apply (QuotientGroup.eq_one_iff _).mp
      change r ⁅z,y⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact (h (r y)).symm
    · intro h v
      obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N v
      symm
      change r z * r y = r y * r z
      rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr (h y)
  have hN : gamma G 2 ≤ N := by
    intro z hz
    change q z ∈ R
    rw [show q z = 1 from (QuotientGroup.eq_one_iff _).mpr hz]
    exact R.one_mem
  have hNC : N ≤ C := by
    intro z hz
    change r z ∈ Subgroup.center (G ⧸ N)
    rw [show r z = 1 from (QuotientGroup.eq_one_iff _).mpr hz]
    exact Subgroup.one_mem _
  have hC : gamma G 1 ≤ C := by
    intro z hz
    exact (hc z).mpr (fun y => hN (Subgroup.commutator_mem_commutator hz (mem_top y)))
  have hCx : x ∈ C := by
    apply (hc x).mpr
    intro y
    change q ⁅x,y⁆ ∈ R
    refine ⟨f y, ⟨y,rfl⟩, ?_⟩
    change ⁅q x,q y⁆ = q ⁅x,y⁆
    rw [map_commutatorElement]
  have hlt : gamma G 1 < C := lt_of_le_not_ge hC (fun h => hx (h hCx))
  have hi : C.relIndex ⊤ ≤ p := by
    rw [Subgroup.relIndex_top_right]
    exact index_le_prime G hp hg h0 C hlt
  have hgen : gamma G 1 ≤ N := by
    apply JZSection.commutator_le_of_cyclic hp ⊤ C N hNC
      (JZSection.relIndex_dvd_prime hp hg _ _ hi)
    rw [Subgroup.commutator_comm]
    exact Subgroup.commutator_le.mpr fun z hz y _ => (hc z).mp hz y
  intro z
  obtain ⟨u, hu, he⟩ := z.property
  have hm : q u ∈ R := hgen hu
  obtain ⟨w,⟨y,rfl⟩,hw⟩ := hm
  exact ⟨y, Subtype.ext (hw.trans he)⟩

theorem width_one_le (hp : p.Prime) (hg : IsPGroup p G)
    (h0 : width G p 0 = 2) : width G p 1 ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hg.isNilpotent
  have hi : 0 < Group.nilpotencyClass G := by
    by_contra! h
    have hb : gamma G 0 = ⊥ :=
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr h
    have hcard := factor_card G hp hg 0
    rw [hb, Subgroup.card_bot, h0] at hcard
    have hlt : 1 < p^2 := one_lt_pow₀ hp.one_lt (by decide)
    apply hlt.not_ge
    rw [hcard]
    exact Nat.le_mul_of_pos_right _ Nat.card_pos
  obtain ⟨x, -, hx⟩ := Set.exists_of_ssubset
    (show (gamma G 1 : Set G) ⊂ (gamma G 0 : Set G) from gamma_lt G hi)
  let f := layerBracket G (i := 0) (x := x) (mem_top _)
  have hf : Function.Surjective f := bracket_onto_second G hp hg h0 hx
  have hk (y : G) : y ∈ f.ker ↔ ⁅x,y⁆ ∈ gamma G 2 := by
    rw [MonoidHom.mem_ker, ← Subtype.coe_inj]
    let q := QuotientGroup.mk' (gamma G 2)
    change ⁅q x,q y⁆ = 1 ↔ _
    rw [← map_commutatorElement]
    exact QuotientGroup.eq_one_iff _
  have hle : gamma G 1 ≤ f.ker := by
    intro y hy
    apply (hk y).mpr
    rw [← commutatorElement_inv]
    exact (gamma G 2).inv_mem (Subgroup.commutator_mem_commutator hy (mem_top x))
  have hlt : gamma G 1 < f.ker := lt_of_le_not_ge hle (fun h =>
    hx (h ((hk x).mpr (by rw [commutatorElement_self]; exact Subgroup.one_mem _))))
  have h := index_le_prime G hp hg h0 _ hlt
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top,
    layer_card G hp hg] at h
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (by rw [pow_one]; exact h)

end Kourovka1489.Adjacent
