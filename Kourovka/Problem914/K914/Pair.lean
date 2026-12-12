import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

/-!
# Commutators in a product of abelian subgroups

We work inside the ambient group, without passing to the subtype of the product.
The proof of Itô's theorem compares the two orders of conjugation on each mixed
commutator. The two trivial-core hypotheses enter only in the centralizer results.
-/

open scoped commutatorElement

namespace K914

variable {G : Type*} [Group G] {A B : Subgroup G}

theorem pair_derived_le (A B : Subgroup G) : ⁅A ⊔ B, A ⊔ B⁆ ≤ A ⊔ B :=
  Subgroup.commutator_le_of_le le_rfl le_rfl

theorem pair_derived_conj_mem {g x : G} (hg : g ∈ A ⊔ B) (hx : x ∈ ⁅A ⊔ B, A ⊔ B⁆) :
    g * x * g⁻¹ ∈ ⁅A ⊔ B, A ⊔ B⁆ :=
  Subgroup.le_normalizer_iff.mp
    (Subgroup.normalizer_commutator_ge_left (A ⊔ B) (A ⊔ B)) g hg x hx

theorem pair_factor_reverse
    (hAB : ∀ g ∈ A ⊔ B, ∃ a ∈ A, ∃ b ∈ B, g = a * b) :
    ∀ g ∈ B ⊔ A, ∃ b ∈ B, ∃ a ∈ A, g = b * a := by
  rw [sup_comm]
  intro g hg
  obtain ⟨a, ha, b, hb, hab⟩ := hAB g⁻¹ ((A ⊔ B).inv_mem hg)
  refine ⟨b⁻¹, B.inv_mem hb, a⁻¹, A.inv_mem ha, ?_⟩
  simpa only [inv_inv, mul_inv_rev] using congrArg Inv.inv hab

section Abelian

variable (hA : ∀ a ∈ A, ∀ a' ∈ A, Commute a a')
    (hB : ∀ b ∈ B, ∀ b' ∈ B, Commute b b')
    (hAB : ∀ g ∈ A ⊔ B, ∃ a ∈ A, ∃ b ∈ B, g = a * b)

include hA hB hAB

/-- For a product of two abelian groups, mixed commutators generate its derived group. -/
theorem pair_derived_eq : ⁅A ⊔ B, A ⊔ B⁆ = ⁅A, B⁆ := by
  refine le_antisymm (Subgroup.commutator_le.mpr ?_)
    (Subgroup.commutator_mono le_sup_left le_sup_right)
  intro u hu v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := hAB u hu
  obtain ⟨c, hc, d, hd, rfl⟩ := hAB v hv
  have hbc : ⁅b, c⁆ ∈ ⁅A, B⁆ := by
    rw [Subgroup.commutator_comm A B]
    exact Subgroup.commutator_mem_commutator hb hc
  have hconj := Subgroup.le_normalizer_iff.mp (Subgroup.normalizer_commutator_ge_left A B)
  rw [commutatorElement_mul_left_eq_conj_mul,
      commutatorElement_mul_right_eq_mul_conj, commutatorElement_mul_right_eq_mul_conj,
      (hB _ hb _ hd).commutator_eq, (hA _ ha _ hc).commutator_eq,
      mul_one, mul_inv_cancel_right, one_mul]
  exact ⁅A, B⁆.mul_mem (hconj a ha _ hbc)
    (hconj c hc _ (Subgroup.commutator_mem_commutator ha hd))

/-- Conjugations from the two factors commute on each mixed commutator. -/
private theorem pair_conj_mixed_comm {a b x y : G}
    (ha : a ∈ A) (hb : b ∈ B) (hx : x ∈ A) (hy : y ∈ B) :
    x * (y * ⁅a, b⁆ * y⁻¹) * x⁻¹ = y * (x * ⁅a, b⁆ * x⁻¹) * y⁻¹ := by
  have ha' : a ∈ A ⊔ B := (le_sup_left : A ≤ A ⊔ B) ha
  have hy' : y ∈ A ⊔ B := (le_sup_right : B ≤ A ⊔ B) hy
  have hb' : b ∈ B ⊔ A := (le_sup_left : B ≤ B ⊔ A) hb
  have hx' : x ∈ B ⊔ A := (le_sup_right : A ≤ B ⊔ A) hx
  obtain ⟨e, he, f, hf, hyaf⟩ := hAB (y * a * y⁻¹)
    ((A ⊔ B).mul_mem ((A ⊔ B).mul_mem hy' ha') ((A ⊔ B).inv_mem hy'))
  obtain ⟨v, hv, u, hu, hxbu⟩ := pair_factor_reverse hAB (x * b * x⁻¹)
    ((B ⊔ A).mul_mem ((B ⊔ A).mul_mem hx' hb') ((B ⊔ A).inv_mem hx'))
  have h_ya (z : G) (hz : z ∈ B) : y * ⁅a, z⁆ * y⁻¹ = ⁅e, z⁆ := by
    rw [conjugate_commutatorElement, hyaf, (hB _ hy _ hz).eq,
        mul_inv_cancel_right, commutatorElement_mul_left_eq_conj_mul,
        (hB _ hf _ hz).commutator_eq]
    simp
  have h_xb (z : G) (hz : z ∈ A) : x * ⁅z, b⁆ * x⁻¹ = ⁅z, v⁆ := by
    rw [conjugate_commutatorElement, hxbu, (hA _ hx _ hz).eq,
        mul_inv_cancel_right, commutatorElement_mul_right_eq_mul_conj,
        (hA _ hz _ hu).commutator_eq]
    simp
  rw [h_ya _ hb, h_xb _ he, h_xb _ ha, h_ya _ hv]

private theorem pair_mixed_comm {a b x y : G}
    (ha : a ∈ A) (hb : b ∈ B) (hx : x ∈ A) (hy : y ∈ B) :
    Commute ⁅x, y⁆ ⁅a, b⁆ := by
  have hh := pair_conj_mixed_comm hA hB hAB ha hb (A.inv_mem hx) (B.inv_mem hy)
  simp only [inv_inv] at hh
  show ⁅x, y⁆ * ⁅a, b⁆ = ⁅a, b⁆ * ⁅x, y⁆
  calc
    _ = x * y * (x⁻¹ * (y⁻¹ * ⁅a, b⁆ * y) * x) * x⁻¹ * y⁻¹ := by
      rw [commutatorElement_def x y]
      group
    _ = _ := by
      rw [hh, commutatorElement_def x y]
      group

/-- Itô's theorem in the ambient group. -/
theorem pair_derived_isMulCommutative : IsMulCommutative (⁅A ⊔ B, A ⊔ B⁆ : Subgroup G) := by
  rw [pair_derived_eq hA hB hAB, ← Subgroup.le_centralizer_iff_isMulCommutative]
  refine Subgroup.commutator_le.mpr ?_
  intro a ha b hb
  refine Subgroup.mem_centralizer_iff.mpr ?_
  intro z hz
  have hle : ⁅A, B⁆ ≤ Subgroup.centralizer ({⁅a, b⁆} : Set G) := by
    refine Subgroup.commutator_le.mpr ?_
    intro x hx y hy
    apply Subgroup.mem_centralizer_iff.mpr
    rintro w (rfl : w = ⁅a, b⁆)
    exact (pair_mixed_comm hA hB hAB ha hb hx hy).symm.eq
  exact (Subgroup.mem_centralizer_iff.mp (hle hz) _ (Set.mem_singleton _)).symm

theorem pair_derived_comm :
    ∀ x ∈ ⁅A ⊔ B, A ⊔ B⁆, ∀ y ∈ ⁅A ⊔ B, A ⊔ B⁆, Commute x y := by
  intro x hx y hy
  have hle := Subgroup.le_centralizer_iff_isMulCommutative.mpr
    (pair_derived_isMulCommutative hA hB hAB)
  exact Subgroup.mem_centralizer_iff.mp (hle hy) x hx

end Abelian

section Corefree

variable (hA : ∀ a ∈ A, ∀ a' ∈ A, Commute a a')
    (hB : ∀ b ∈ B, ∀ b' ∈ B, Commute b b')
    (hAB : ∀ g ∈ A ⊔ B, ∃ a ∈ A, ∃ b ∈ B, g = a * b)
    (hcA : ∀ a ∈ A, (∀ b ∈ B, b * a * b⁻¹ ∈ A) → a = 1)
    (hcB : ∀ b ∈ B, (∀ a ∈ A, a * b * a⁻¹ ∈ B) → b = 1)

include hB hcA in
theorem pair_disjoint : Disjoint A B := by
  refine Subgroup.disjoint_def.mpr ?_
  intro x hx hy
  apply hcA x hx
  intro b hb
  rwa [(hB _ hb _ hy).eq, mul_inv_cancel_right]

include hA hAB hcB in
theorem pair_mem_left_of_commute {x : G} (hx : x ∈ A ⊔ B)
    (hc : ∀ a ∈ A, Commute a x) : x ∈ A := by
  obtain ⟨u, hu, v, hv, rfl⟩ := hAB x hx
  have hv1 : v = 1 := by
    apply hcB v hv
    intro a ha
    have h : Commute a v := by
      have he := (hc a ha).eq
      rw [← mul_assoc, (hA _ ha _ hu).eq, mul_assoc, mul_assoc] at he
      exact mul_left_cancel he
    rwa [h.eq, mul_inv_cancel_right]
  rwa [hv1, mul_one]

include hA hB hAB hcA hcB

theorem pair_derived_centralizer_left :
    ∀ x ∈ ⁅A ⊔ B, A ⊔ B⁆, (∀ a ∈ A, Commute a x) → x = 1 := by
  intro x hx hcomm
  have hxH := pair_derived_le A B hx
  have hxA := pair_mem_left_of_commute hA hAB hcB hxH hcomm
  apply hcA x hxA
  intro b hb
  have hbH : b ∈ A ⊔ B := (le_sup_right : B ≤ A ⊔ B) hb
  apply pair_mem_left_of_commute hA hAB hcB
    ((A ⊔ B).mul_mem ((A ⊔ B).mul_mem hbH hxH) ((A ⊔ B).inv_mem hbH))
  intro a ha
  have haH : a ∈ A ⊔ B := (le_sup_left : A ≤ A ⊔ B) ha
  have hd := Subgroup.commutator_mem_commutator ((A ⊔ B).inv_mem hbH) haH
  have hh : Commute (b⁻¹ * a * b) x := by
    have hh' := (pair_derived_comm hA hB hAB _ hd _ hx).mul_left (hcomm a ha)
    simpa only [commutatorElement_def, inv_inv, mul_assoc, inv_mul_cancel, mul_one] using hh'
  show a * (b * x * b⁻¹) = b * x * b⁻¹ * a
  calc
    _ = b * ((b⁻¹ * a * b) * x) * b⁻¹ := by group
    _ = _ := by rw [hh.eq]; group

theorem pair_derived_centralizer_right :
    ∀ x ∈ ⁅A ⊔ B, A ⊔ B⁆, (∀ b ∈ B, Commute b x) → x = 1 := by
  rw [sup_comm]
  exact pair_derived_centralizer_left hB hA (pair_factor_reverse hAB) hcB hcA

theorem pair_derived_inf_left : ⁅A ⊔ B, A ⊔ B⁆ ⊓ A = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  exact Subgroup.mem_bot.mpr
    (pair_derived_centralizer_left hA hB hAB hcA hcB x hx.1 fun a ha => hA _ ha _ hx.2)

theorem pair_derived_inf_right : ⁅A ⊔ B, A ⊔ B⁆ ⊓ B = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  exact Subgroup.mem_bot.mpr
    (pair_derived_centralizer_right hA hB hAB hcA hcB x hx.1 fun b hb => hB _ hb _ hx.2)

end Corefree

end K914
