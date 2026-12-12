import Kourovka1489.GradedTransition
import Kourovka1489.InitialWidths

/-! # Avoiding transition kernels while keeping a small centralizer -/
namespace Kourovka1489
open Finset Kourovka1489.Graded
open scoped commutatorElement
universe u
variable (G : Type u) [Group G] [Finite G] {p r i B : ℕ}

theorem kernel_card (hp : p.Prime) (hG : IsPGroup p G) (hi : i+1 < Group.nilpotencyClass G) :
    (transitionKernel G i).ncard * p ≤ Nat.card G := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  let K := ⨅ x : gamma G i, (layerBracket G x.property).ker
  have hK (y : G) : y ∈ K ↔ y ∈ transitionKernel G i := by
    unfold K; rw [Subgroup.mem_iInf]
    have hiff (x : gamma G i) : y ∈ (layerBracket G x.property).ker ↔
        ⁅(x : G),y⁆ ∈ gamma G (i+2) := by
      rw [MonoidHom.mem_ker, Subtype.ext_iff]
      change ⁅QuotientGroup.mk' (gamma G (i+2)) (x : G), QuotientGroup.mk' (gamma G (i+2)) y⁆ =
        1 ↔ _
      rw [← map_commutatorElement]
      exact QuotientGroup.eq_one_iff _
    simp only [hiff]
    exact ⟨fun h x hx => h ⟨x,hx⟩,fun h x => h x x.property⟩
  have hlt : K < ⊤ := by
    apply lt_of_le_not_ge le_top
    intro h
    apply (gamma_lt G hi).not_ge
    exact Subgroup.commutator_le.mpr (fun x hx y _ => (hK y).mp (h (Subgroup.mem_top y)) x hx)
  have h := Power.subgroup_step hp hG hlt
  rw [Subgroup.card_top] at h
  have eq : transitionKernel G i = (K : Set G) := Set.ext fun x => (hK x).symm
  rw [eq, ← Nat.card_coe_set_eq]
  exact h

theorem avoid_small (hp : p.Prime) (hG : IsPGroup p G) (U : Set G)
    (hu : U.ncard*p ≤ B*Nat.card G)
    (hk : p * Nat.card (ConjClasses G) + B*p^(r+1) < p*p^(r+1)) :
    ∃ x : G, x ∉ U ∧ Nat.card (Subgroup.centralizer {x}) ≤ p^r := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let := Fintype.ofFinite G
  let s := (Set.toFinite Uᶜ).toFinset
  have hcard : U.ncard + s.card = Nat.card G := by
    rw [show s.card = Uᶜ.ncard from (Set.ncard_eq_toFinset_card _ _).symm]
    exact Set.ncard_add_ncard_compl U
  by_contra! h
  have hle : s.card * p^(r+1) ≤ Nat.card (ConjClasses G)*Nat.card G := by
    calc
      _ = ∑ _x ∈ s, p^(r+1) := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ x ∈ s, Nat.card (Subgroup.centralizer {x}) := by
        apply sum_le_sum
        intro x hx
        have he := h x (show x ∈ Uᶜ from (Set.Finite.mem_toFinset _).mp hx)
        obtain ⟨k, ht⟩ := (hG.to_subgroup (Subgroup.centralizer {x})).exists_card_eq
        rw [ht,Nat.pow_lt_pow_iff_right hp.one_lt] at he
        rw [ht,Nat.pow_le_pow_iff_right hp.one_lt]
        exact he
      _ ≤ ∑ x : G, Nat.card (Subgroup.centralizer {x}) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := JZCount.centralizer_sum G
  have h1 := Nat.mul_le_mul_right (p^(r+1)) hu
  have h2 := Nat.mul_le_mul_left p hle
  have h3 := Nat.mul_lt_mul_of_pos_right hk (Nat.card_pos (α:=G))
  have h4 := congrArg (fun x => p*x*p^(r+1)) hcard
  linarith

open scoped Classical in
theorem avoid_kernels (hp : p.Prime) (hG : IsPGroup p G) (I : Finset ℕ)
    (hi : ∀ i ∈ I, i+1 < Group.nilpotencyClass G)
    (hB : (I.image (transitionKernel G)).card ≤ B)
    (hk : p * Nat.card (ConjClasses G) + B*p^(r+1) < p*p^(r+1)) :
    ∃ x : G, (∀ i ∈ I, x ∉ transitionKernel G i) ∧ Nat.card (Subgroup.centralizer {x}) ≤ p^r := by
  classical
  let J := I.image (transitionKernel G)
  let U := ⋃ (T : Set G) (_ : T ∈ J), T
  have hu : U.ncard*p ≤ B*Nat.card G := by
    calc
      _ ≤ (∑ T ∈ J, T.ncard)*p := Nat.mul_le_mul_right _ (J.set_ncard_biUnion_le id)
      _ = ∑ T ∈ J, T.ncard*p := by rw [sum_mul]
      _ ≤ ∑ _T ∈ J, Nat.card G := by
        apply sum_le_sum
        intro T hT
        obtain ⟨i,hi',rfl⟩ := mem_image.mp hT
        exact kernel_card G hp hG (hi i hi')
      _ = J.card * Nat.card G := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hB
  obtain ⟨x,hx,hz⟩ := avoid_small G hp hG U hu hk
  exact ⟨x,fun i hi h => hx (Set.mem_iUnion₂.mpr ⟨_, mem_image_of_mem _ hi, h⟩),hz⟩

end Kourovka1489
