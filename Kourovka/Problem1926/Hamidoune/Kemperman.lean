import Hamidoune.Transform
import Hamidoune.Extremal

set_option autoImplicit false
namespace Hamidoune
open Finset
variable {G : Type*} [Group G] [DecidableEq G]

private def centre (A B : Finset G) (s t : G) : Finset G :=
  lt A s ∩ rt B t⁻¹

private def valAt (penalty : Bool) (z : G) (A B : Finset G) : ℤ :=
  (A.card : ℤ) + B.card - if penalty then (rep A B z : ℤ) else 0

private def stable (A B : Finset G) (s t : G) : Prop :=
  ∀ x ∈ centre A B s t, rt A x = A ∧ lt B x = B

variable {A B D : Finset G} {z s t x : G}

private theorem mem_centre : x ∈ centre A B s t ↔ s * x ∈ A ∧ x * t ∈ B := by
  simp [centre]

private theorem centre_card (hs : s ∈ A) (ht : t ∈ B) (hd : supp A B ⊆ D) :
    A.card + B.card ≤ D.card + (centre A B s t).card := by
  have hf : Function.Injective (fun y : G => s * y * t) :=
    fun _ _ h => mul_left_cancel (mul_right_cancel h)
  have hu : ((lt A s ∪ rt B t⁻¹).image (fun y => s * y * t)) ⊆ D := by
    intro g hg
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hg
    apply hd
    rcases mem_union.mp hy with ha | hb
    · exact mul_mem (mem_lt.mp ha) ht
    · rw [mul_assoc]
      exact mul_mem hs (by simpa using hb)
  have h := card_le_card hu
  rw [card_image_of_injective _ hf] at h
  have h' := card_union_add_card_inter (lt A s) (rt B t⁻¹)
  rw [card_lt, card_rt] at h'
  unfold centre
  omega

private theorem optimum (penalty : Bool) (hz : z ∈ supp A B) (hd : supp A B ⊆ D) :
    ∃ X Y : Finset G, ∃ a b : G,
      a ∈ X ∧ b ∈ Y ∧ a * b = z ∧ supp X Y ⊆ D ∧ stable X Y a b ∧
      valAt penalty z A B ≤ valAt penalty z X Y := by
  let P := fun X Y : Finset G => z ∈ supp X Y ∧ supp X Y ⊆ D
  have hb : ∀ X Y, P X Y → valAt penalty z X Y ≤ 2 * (D.card : ℤ) := by
    intro X Y h
    obtain ⟨a, ha, b, hb, _⟩ := mem_supp.mp h.1
    have h₁ := (card_le_supp_left (A := X) (B := Y) ⟨b, hb⟩).trans (card_le_card h.2)
    have h₂ := (card_le_supp_right (A := X) (B := Y) ⟨a, ha⟩).trans (card_le_card h.2)
    cases penalty <;> simp [valAt] <;> omega
  obtain ⟨X, Y, hXY, hmax⟩ := extreme P (valAt penalty z) hb ⟨A, B, hz, hd⟩
  obtain ⟨a, ha, b, hb', he⟩ := mem_supp.mp hXY.1
  refine ⟨X, Y, a, b, ha, hb', he, hXY.2, ?_, (hmax A B ⟨hz, hd⟩).1⟩
  intro u hu
  obtain ⟨hau, hub⟩ := mem_centre.mp hu
  have hp : P (X ∪ rt X u) (Y ∩ lt Y u) :=
    ⟨he ▸ plus_mem ha hb' hau hub, (plus_supp X Y u).trans hXY.2⟩
  have hm : P (X ∩ rt X u) (Y ∪ lt Y u) :=
    ⟨he ▸ minus_mem ha hb' hau hub, (minus_supp X Y u).trans hXY.2⟩
  have havg : 2 * valAt penalty z X Y ≤
      valAt penalty z (X ∪ rt X u) (Y ∩ lt Y u) +
      valAt penalty z (X ∩ rt X u) (Y ∪ lt Y u) := by
    have h₁ := rep_transform X Y u z
    have h₂ := rt_sum X u
    have h₃ := lt_sum Y u
    cases penalty <;> simp [valAt] <;> omega
  obtain ⟨hp₁, hp₂⟩ := hmax _ _ hp
  obtain ⟨hm₁, hm₂⟩ := hmax _ _ hm
  have hle := (hp₂ (by omega)).1
  have hlt : lt Y u = Y := by
    have hy : Y ∩ lt Y u = Y := eq_of_subset_of_card_le inter_subset_left hle
    apply Eq.symm
    apply eq_of_subset_of_card_le _ (card_lt Y u).le
    simpa only [hy] using (inter_subset_right : Y ∩ lt Y u ⊆ lt Y u)
  have hr := (hm₂ (by omega)).2 (by rw [hlt, union_idempotent])
  refine ⟨?_, hlt⟩
  have hx : X ∩ rt X u = X := eq_of_subset_of_card_le inter_subset_left hr
  apply Eq.symm
  apply eq_of_subset_of_card_le _ (card_rt X u).le
  simpa only [hx] using (inter_subset_right : X ∩ rt X u ⊆ rt X u)

private theorem centre_inv (hs : s ∈ A) (ht : t ∈ B) (h : stable A B s t)
    (hx : x ∈ centre A B s t) : x⁻¹ ∈ centre A B s t := by
  obtain ⟨ha, hb⟩ := h x hx
  apply mem_centre.mpr
  constructor
  · exact mem_rt.mp (show s ∈ rt A x by rwa [ha])
  · rw [← hb]
    exact mem_lt.mpr (by simp [ht])

private theorem centre_mul (h : stable A B s t) {y : G}
    (hx : x ∈ centre A B s t) (hy : y ∈ centre A B s t) : x * y ∈ centre A B s t := by
  apply mem_centre.mpr
  constructor
  · rw [← mul_assoc, ← (h y hy).1]
    exact mem_rt.mpr (by simpa using (mem_centre.mp hx).1)
  · rw [mul_assoc]
    exact mem_lt.mp (show y * t ∈ lt B x by rw [(h x hx).2]; exact (mem_centre.mp hy).2)

private theorem centre_bound {m : ℕ} (hs : s ∈ A) (ht : t ∈ B) (hd : supp A B ⊆ D)
    (hm : Bound D m) (h : stable A B s t) : (centre A B s t).card ≤ m := by
  let C := centre A B s t
  let T := lt (rt C t) t
  have hT : ∀ y : G, y ∈ T ↔ t * y * t⁻¹ ∈ C := by
    intro y
    rw [show T = lt (rt C t) t from rfl, mem_lt, mem_rt]
  let H : Subgroup G := {
    carrier := ↑T
    one_mem' := (hT 1).mpr (by simp [C, mem_centre, hs, ht])
    mul_mem' := by
      intro u v hu hv
      apply (hT (u * v)).mpr
      simpa [mul_assoc] using centre_mul h ((hT u).mp hu) ((hT v).mp hv)
    inv_mem' := by
      intro u hu
      apply (hT u⁻¹).mpr
      simpa [mul_assoc] using centre_inv hs ht h ((hT u).mp hu)
  }
  have hc : Nat.card H = C.card := by
    change Nat.card ↥T = C.card
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact (card_lt _ _).trans (card_rt _ _)
  change C.card ≤ m
  rw [← hc]
  apply hm H (s * t)
  intro u hu
  have hu' := (mem_centre.mp ((hT u).mp hu)).2
  rw [mul_assoc]
  exact hd (mul_mem hs (by simpa using hu'))

private theorem centre_rep (hs : s ∈ A) (ht : t ∈ B) (h : stable A B s t) :
    (centre A B s t).card ≤ rep A B (s * t) := by
  let f : G → G × G := fun y => (s * y, y⁻¹ * t)
  have hf : Function.Injective f := fun _ _ he => mul_left_cancel (congrArg Prod.fst he)
  rw [← card_image_of_injective _ hf]
  apply card_le_card
  intro p hp
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
  refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_centre.mp hy).1,
    (mem_centre.mp (centre_inv hs ht h hy)).2⟩, ?_⟩
  simp [f, mul_assoc]

theorem kemperman {A B D : Finset G} {m : ℕ} (ha : A.Nonempty) (hb : B.Nonempty)
    (hs : supp A B ⊆ D) (hm : Bound D m) : A.card + B.card ≤ D.card + m := by
  obtain ⟨s, hs'⟩ := ha
  obtain ⟨t, ht⟩ := hb
  obtain ⟨X, Y, a, b, h₁, h₂, _, hd, h, hv⟩ := optimum false (mul_mem hs' ht) hs
  have hu := centre_card h₁ h₂ hd
  have hc := centre_bound h₁ h₂ hd hm h
  simp [valAt] at hv
  omega

theorem scherk {A B : Finset G} {z : G} (hz : z ∈ supp A B) :
    A.card + B.card ≤ (supp A B).card + rep A B z := by
  obtain ⟨X, Y, a, b, h₁, h₂, he, hd, h, hv⟩ := optimum true hz (Subset.refl _)
  have hu := centre_card h₁ h₂ hd
  have hc := centre_rep h₁ h₂ h
  rw [he] at hc
  simp [valAt] at hv
  omega

end Hamidoune
