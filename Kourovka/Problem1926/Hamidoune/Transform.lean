import Hamidoune.Basic

set_option autoImplicit false
namespace Hamidoune
open Finset
variable {G : Type*} [Group G] [DecidableEq G]

theorem rep_unique {A B : Finset G} {a b c d : G} (ha : a ∈ A) (hb : b ∈ B)
    (hc : c ∈ A) (hd : d ∈ B) (he : a * b = c * d) (hr : rep A B (a * b) = 1) : a = c := by
  unfold rep at hr
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hr
  have h₁ : (a, b) ∈ ({p} : Finset (G × G)) := by
    rw [← hp]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have h₂ : (c, d) ∈ ({p} : Finset (G × G)) := by
    rw [← hp]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hc, hd⟩, he.symm⟩
  exact congrArg Prod.fst ((mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm)

theorem rt_sum (A : Finset G) (x : G) :
    (A ∪ rt A x).card + (A ∩ rt A x).card = 2 * A.card := by
  rw [card_union_add_card_inter, card_rt, two_mul]

theorem lt_sum (B : Finset G) (x : G) :
    (B ∪ lt B x).card + (B ∩ lt B x).card = 2 * B.card := by
  rw [card_union_add_card_inter, card_lt, two_mul]

private def cells (A B : Finset G) (p : G → Prop) [DecidablePred p] : Finset (G × G) :=
  (A ×ˢ B).filter (fun y => p (y.1 * y.2))

omit [DecidableEq G] in
private theorem mem_cells {A B : Finset G} {p : G → Prop} [DecidablePred p] {y : G × G} :
    y ∈ cells A B p ↔ (y.1 ∈ A ∧ y.2 ∈ B) ∧ p (y.1 * y.2) := by
  rw [cells, mem_filter, mem_product]

private theorem cells_shift (A B : Finset G) (x : G) (p : G → Prop) [DecidablePred p] :
    (cells (rt A x) (lt B x) p).card ≤ (cells A B p).card := by
  let f : G × G → G × G := fun y => (y.1 * x⁻¹, x * y.2)
  have hi : Function.Injective f := by
    intro u v h
    exact Prod.ext (mul_right_cancel (congrArg Prod.fst h)) (mul_left_cancel (congrArg Prod.snd h))
  rw [← card_image_of_injective _ hi]
  apply card_le_card
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  obtain ⟨⟨ha, hb⟩, hp⟩ := mem_cells.mp hz
  exact mem_cells.mpr ⟨⟨mem_rt.mp ha, mem_lt.mp hb⟩, by simpa [f, mul_assoc] using hp⟩

/-- The union of the two new rectangles shrinks. Their intersection is unchanged. -/
private theorem cells_transform (A B : Finset G) (x : G) (p : G → Prop) [DecidablePred p] :
    (cells (A ∪ rt A x) (B ∩ lt B x) p).card +
    (cells (A ∩ rt A x) (B ∪ lt B x) p).card ≤ 2 * (cells A B p).card := by
  let U := cells A B p
  let V := cells (rt A x) (lt B x) p
  let P := cells (A ∪ rt A x) (B ∩ lt B x) p
  let Q := cells (A ∩ rt A x) (B ∪ lt B x) p
  have hu : P ∪ Q ⊆ U ∪ V := by
    intro y hy
    simp only [P, Q, U, V, mem_cells, mem_union, mem_inter] at hy ⊢
    rcases hy with ⟨⟨ha | ha, hb, hd⟩, hp⟩ | ⟨⟨⟨ha, hc⟩, hb | hb⟩, hp⟩
    · exact Or.inl ⟨⟨ha, hb⟩, hp⟩
    · exact Or.inr ⟨⟨ha, hd⟩, hp⟩
    · exact Or.inl ⟨⟨ha, hb⟩, hp⟩
    · exact Or.inr ⟨⟨hc, hb⟩, hp⟩
  have hi : P ∩ Q ⊆ U ∩ V := by
    intro y hy
    simp only [P, Q, U, V, mem_cells, mem_union, mem_inter] at hy ⊢
    obtain ⟨⟨⟨_, hb, hd⟩, hp⟩, ⟨⟨ha, hc⟩, _⟩, _⟩ := hy
    exact ⟨⟨⟨ha, hb⟩, hp⟩, ⟨⟨hc, hd⟩, hp⟩⟩
  have hv : V.card ≤ U.card := cells_shift A B x p
  change P.card + Q.card ≤ 2 * U.card
  rw [← card_union_add_card_inter]
  apply (Nat.add_le_add (card_le_card hu) (card_le_card hi)).trans
  rw [card_union_add_card_inter, two_mul]
  exact Nat.add_le_add_left hv _

theorem rep_transform (A B : Finset G) (x z : G) :
    rep (A ∪ rt A x) (B ∩ lt B x) z + rep (A ∩ rt A x) (B ∪ lt B x) z ≤ 2 * rep A B z :=
  cells_transform A B x (fun g => g = z)

theorem outside_transform (A B D : Finset G) (x : G) :
    outside (A ∪ rt A x) (B ∩ lt B x) D + outside (A ∩ rt A x) (B ∪ lt B x) D ≤
    2 * outside A B D :=
  cells_transform A B x (fun g => g ∉ D)

theorem plus_supp (A B : Finset G) (x : G) :
    supp (A ∪ rt A x) (B ∩ lt B x) ⊆ supp A B := by
  intro z hz
  have h := rep_pos.mpr hz
  have h' := rep_transform A B x z
  exact rep_pos.mp (by omega)

theorem minus_supp (A B : Finset G) (x : G) :
    supp (A ∩ rt A x) (B ∪ lt B x) ⊆ supp A B := by
  intro z hz
  have h := rep_pos.mpr hz
  have h' := rep_transform A B x z
  exact rep_pos.mp (by omega)

variable {A B : Finset G} {s t x : G}

theorem plus_mem (hs : s ∈ A) (ht : t ∈ B) (_hsx : s * x ∈ A) (hxt : x * t ∈ B) :
    s * t ∈ supp (A ∪ rt A x) (B ∩ lt B x) :=
  mul_mem (mem_union.mpr (.inl hs)) (mem_inter.mpr ⟨ht, mem_lt.mpr hxt⟩)

theorem minus_mem (hs : s ∈ A) (ht : t ∈ B) (hsx : s * x ∈ A) (_hxt : x * t ∈ B) :
    s * t ∈ supp (A ∩ rt A x) (B ∪ lt B x) := by
  apply mem_supp.mpr
  exact ⟨s * x, mem_inter.mpr ⟨hsx, mem_rt.mpr (by simp [hs])⟩, x⁻¹ * t,
    mem_union.mpr (.inr (mem_lt.mpr (by simp [ht]))), by simp [mul_assoc]⟩

end Hamidoune
