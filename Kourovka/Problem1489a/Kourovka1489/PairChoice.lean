import Kourovka1489.Avoidance

/-! # Choosing two elements and their product over the original field -/
namespace Kourovka1489.Pair
open Finset
open scoped Classical
universe u
variable {G : Type u} [Group G] [Finite G] {p B C i j : ℕ}

/-- The number of exceptional elements is measured as a multiple of |G|/p. -/
def Small (p B : ℕ) (U : Set G) : Prop := U.ncard*p ≤ B*Nat.card G

omit [Group G] [Finite G] in
theorem Small.union {U V : Set G} (h : Small p B U) (k : Small p C V) :
    Small p (B+C) (U ∪ V) := by
  unfold Small at *
  have := Nat.mul_le_mul_right p (Set.ncard_union_le U V)
  rw [add_mul] at this ⊢
  omega

omit [Finite G] in
theorem Small.shift {U : Set G} (h : Small p B U) (x : G) :
    Small p B ((fun y => x*y) ⁻¹' U) := by
  have he : (fun y => x*y) ⁻¹' U = (fun y => x⁻¹*y) '' U := by
    ext z
    exact ⟨fun hz => ⟨x*z,hz,inv_mul_cancel_left _ _⟩,by
      rintro ⟨y,hy,rfl⟩
      simpa using hy⟩
  unfold Small
  rw [he,Set.ncard_image_of_injective _ (mul_right_injective _)]
  exact h

theorem Small.avoid {U : Set G} (h : Small p B U) (hb : B < p) : ∃ x, x ∉ U := by
  by_contra! hu
  have he : U = Set.univ := Set.eq_univ_of_forall hu
  unfold Small at h
  rw [he, Set.ncard_univ,mul_comm] at h
  exact (Nat.not_lt.mpr h) (Nat.mul_lt_mul_of_pos_right hb Nat.card_pos)

theorem subgroup (hp : p.Prime) (hG : IsPGroup p G) (H : Subgroup G) (hH : H ≠ ⊤) :
    Small p 1 (H : Set G) := by
  have h := Power.subgroup_step hp hG (lt_top_iff_ne_top.mpr hH)
  rw [Subgroup.card_top] at h
  unfold Small
  rw [← Nat.card_coe_set_eq, one_mul]
  exact h

theorem centralizers (hp : p.Prime) (hG : IsPGroup p G)
    (hk : Nat.card (ConjClasses G) ≤ C*p^3) :
    Small p C {x : G | p^3 < Nat.card (Subgroup.centralizer {x})} := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let := Fintype.ofFinite G
  let U := {x : G | p^3 < Nat.card (Subgroup.centralizer {x})}
  let s := (Set.toFinite U).toFinset
  have hle : s.card * p^4 ≤ Nat.card (ConjClasses G)*Nat.card G := by
    calc
      _ = ∑ _x ∈ s, p^4 := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ x ∈ s, Nat.card (Subgroup.centralizer {x}) := by
        apply sum_le_sum
        intro x hx
        have he : p^3 < Nat.card (Subgroup.centralizer {x}) := (Set.Finite.mem_toFinset _).mp hx
        obtain ⟨k, ht⟩ := (hG.to_subgroup (Subgroup.centralizer {x})).exists_card_eq
        rw [ht,Nat.pow_lt_pow_iff_right hp.one_lt] at he
        rw [ht,Nat.pow_le_pow_iff_right hp.one_lt]
        exact he
      _ ≤ ∑ x : G, Nat.card (Subgroup.centralizer {x}) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := JZCount.centralizer_sum G
  change U.ncard*p ≤ _
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite U)]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos 3)
  calc
    _ = s.card * p^4 := by change s.card * p * p^3 = _; ring
    _ ≤ _ := hle
    _ ≤ (C*p^3) * Nat.card G := Nat.mul_le_mul_right _ hk
    _ = _ := by ring

theorem kernels (hp : p.Prime) (hG : IsPGroup p G) (I : Finset ℕ)
    (hi : ∀ i ∈ I, i+1 < Group.nilpotencyClass G)
    (hB : (I.image (Graded.transitionKernel G)).card ≤ B) :
    Small p B (⋃ i ∈ I, Graded.transitionKernel G i) := by
  let J := I.image (Graded.transitionKernel G)
  unfold Small
  have he : (⋃ i ∈ I, Graded.transitionKernel G i) = ⋃ T ∈ J, T := by
    ext x
    simp [J]
  rw [he]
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

end Kourovka1489.Pair
