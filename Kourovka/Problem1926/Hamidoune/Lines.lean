import Hamidoune.Counts

set_option autoImplicit false

namespace Hamidoune
open Finset
variable {G : Type*} [Group G] [DecidableEq G]
variable {A B D : Finset G} {a b x : G}

theorem outside_row (a : G) (B D : Finset G) :
    outside {a} B D = (B.filter (fun b => a * b ∉ D)).card := by
  have he : (({a} ×ˢ B).filter (fun p : G × G => p.1 * p.2 ∉ D)) =
      {a} ×ˢ (B.filter (fun b => a * b ∉ D)) := by
    ext ⟨u,v⟩
    by_cases h : a = u <;> simp [h]
  rw [outside, he, card_product, card_singleton, one_mul]

theorem outside_col (A : Finset G) (b : G) (D : Finset G) :
    outside A {b} D = (A.filter (fun a => a * b ∉ D)).card := by
  have he : ((A ×ˢ {b}).filter (fun p : G × G => p.1 * p.2 ∉ D)) =
      (A.filter (fun a => a * b ∉ D)) ×ˢ {b} := by
    ext ⟨u,v⟩
    by_cases h : b = v <;> simp [h]
  rw [outside, he, card_product, card_singleton, mul_one]

theorem outside_erase_row (ha : a ∈ A) :
    outside (A.erase a) B D + outside {a} B D = outside A B D := by
  have hd : Disjoint (((A.erase a) ×ˢ B).filter (fun p => p.1 * p.2 ∉ D))
      (({a} ×ˢ B).filter (fun p : G × G => p.1 * p.2 ∉ D)) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    exact (mem_erase.mp (mem_product.mp (mem_filter.mp hp).1).1).1
      (mem_singleton.mp (mem_product.mp (mem_filter.mp hq).1).1)
  have he : A.erase a ∪ {a} = A := by
    ext z
    by_cases h : z = a <;> simp [h, ha]
  unfold outside
  rw [← card_union_of_disjoint hd, ← filter_union, ← union_product, he]

theorem outside_erase_col (hb : b ∈ B) :
    outside A (B.erase b) D + outside A {b} D = outside A B D := by
  have hd : Disjoint ((A ×ˢ (B.erase b)).filter (fun p => p.1 * p.2 ∉ D))
      ((A ×ˢ {b}).filter (fun p : G × G => p.1 * p.2 ∉ D)) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    exact (mem_erase.mp (mem_product.mp (mem_filter.mp hp).1).2).1
      (mem_singleton.mp (mem_product.mp (mem_filter.mp hq).1).2)
  have he : B.erase b ∪ {b} = B := by
    ext z
    by_cases h : z = b <;> simp [h, hb]
  unfold outside
  rw [← card_union_of_disjoint hd, ← filter_union, ← product_union, he]

/-- Entries in one row are distinct. -/
theorem row_card_le (a : G) (B D : Finset G) :
    B.card ≤ D.card + outside {a} B D := by
  rw [outside_row]
  have h : (B.filter (fun b => a * b ∈ D)).card ≤ D.card := by
    apply card_le_card_of_injOn (fun b => a * b)
    · intro b hb
      exact (mem_filter.mp hb).2
    · intro u _ v _ he
      exact mul_left_cancel he
  have ht := card_filter_add_card_filter_not (s := B) (fun b => a * b ∈ D)
  omega

/-- Entries in one column are distinct. -/
theorem col_card_le (A : Finset G) (b : G) (D : Finset G) :
    A.card ≤ D.card + outside A {b} D := by
  rw [outside_col]
  have h : (A.filter (fun a => a * b ∈ D)).card ≤ D.card := by
    apply card_le_card_of_injOn (fun a => a * b)
    · intro a ha
      exact (mem_filter.mp ha).2
    · intro u _ v _ he
      exact mul_right_cancel he
  have ht := card_filter_add_card_filter_not (s := A) (fun a => a * b ∈ D)
  omega

theorem score_two (h : A.card = 2 ∨ B.card = 2) : score A B D ≤ 4 := by
  unfold score
  rcases h with ha | hb
  · obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp ha
    have he : ({u,v} : Finset G).erase u = {v} := by simp [hne]
    have ht := outside_erase_row (A := {u,v}) (B := B) (D := D) (a := u) (by simp)
    rw [he] at ht
    have hu := row_card_le u B D
    have hv := row_card_le v B D
    omega
  · obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp hb
    have he : ({u,v} : Finset G).erase u = {v} := by simp [hne]
    have ht := outside_erase_col (A := A) (B := {u,v}) (D := D) (b := u) (by simp)
    rw [he] at ht
    have hu := col_card_le A u D
    have hv := col_card_le A v D
    omega

/-- If the first transform has only one column, its entries come from two
columns of the old table. -/
theorem score_P_single (hc : ∀ b ∈ B, outside A {b} D ≤ 1)
    (h : (B ∩ lt B x).card = 1) : score (A ∪ rt A x) (B ∩ lt B x) D ≤ 4 := by
  obtain ⟨v,hv⟩ := card_eq_one.mp h
  have hm : v ∈ B ∩ lt B x := by rw [hv]; exact mem_singleton_self v
  have h1 := hc v (mem_inter.mp hm).1
  have h2 := hc (x * v) (mem_lt.mp (mem_inter.mp hm).2)
  have hu : outside (A ∪ rt A x) {v} D ≤ outside A {v} D + outside A {x * v} D := by
    rw [outside_col, outside_col, outside_col, filter_union]
    refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    apply card_le_card_of_injOn (fun a => a * x⁻¹)
    · intro a ha
      obtain ⟨hr, ho⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨mem_rt.mp hr, ?_⟩
      simpa only [mul_assoc, inv_mul_cancel_left] using ho
    · intro u _ w _ he
      exact mul_right_cancel he
  have hs := col_card_le (A ∪ rt A x) v D
  rw [hv, score, card_singleton]
  omega

/-- If the second transform has only one row, its entries come from two
rows of the old table. -/
theorem score_Q_single (hr : ∀ a ∈ A, outside {a} B D ≤ 1)
    (h : (A ∩ rt A x).card = 1) : score (A ∩ rt A x) (B ∪ lt B x) D ≤ 4 := by
  obtain ⟨u,hu⟩ := card_eq_one.mp h
  have hm : u ∈ A ∩ rt A x := by rw [hu]; exact mem_singleton_self u
  have h1 := hr u (mem_inter.mp hm).1
  have h2 := hr (u * x⁻¹) (mem_rt.mp (mem_inter.mp hm).2)
  have hv : outside {u} (B ∪ lt B x) D ≤ outside {u} B D + outside {u * x⁻¹} B D := by
    rw [outside_row, outside_row, outside_row, filter_union]
    refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    apply card_le_card_of_injOn (fun b => x * b)
    · intro b hb
      obtain ⟨hl, ho⟩ := mem_filter.mp hb
      refine mem_filter.mpr ⟨mem_lt.mp hl, ?_⟩
      simpa only [mul_assoc, inv_mul_cancel_left] using ho
    · intro v _ w _ he
      exact mul_left_cancel he
  have hs := row_card_le u (B ∪ lt B x) D
  rw [hu, score, card_singleton]
  omega

end Hamidoune
