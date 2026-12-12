import Hamidoune.Lines
import Hamidoune.Kemperman

/-!
We hold the set D fixed under all changes of the factors. An outside cell
always costs one, even when several cells have the same product.
-/

set_option autoImplicit false
namespace Hamidoune
open Finset
variable {G : Type*} [Group G] [DecidableEq G]
variable {A B D M X Y : Finset G} {a b x z : G} {m : ℕ}

private def admissible (M D A B : Finset G) : Prop :=
  2 ≤ A.card ∧ 2 ≤ B.card ∧ supp A B ⊆ M ∧ Mark A B D

private def Best (M D A B : Finset G) : Prop :=
  ∀ X Y, admissible M D X Y → score X Y D ≤ score A B D ∧
    (score X Y D = score A B D → B.card ≤ Y.card ∧ (B.card = Y.card → A.card ≤ X.card))

private theorem rep_mono_sub (hX : X ⊆ A) (hY : Y ⊆ B) (z : G) :
    rep X Y z ≤ rep A B z := by
  apply card_le_card
  intro p hp
  obtain ⟨h, he⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hX (mem_product.mp h).1, hY (mem_product.mp h).2⟩, he⟩

/-- If deleting a line would not lower the score, extremality rules out
a surviving mark. Counting on the two supports rules out its loss as well. -/
private theorem no_deletion (h : admissible M D A B) (opt : Best M D A B)
    (hm : Bound D m) (hm2 : 2 ≤ m) (big : 2 * (m : ℤ) < score A B D)
    (hX : X ⊆ A) (hY : Y ⊆ B) (hx : 2 ≤ X.card) (hy : 2 ≤ Y.card)
    (loss : X.card + Y.card + 1 = A.card + B.card)
    (gain : score A B D ≤ score X Y D) : False := by
  obtain ⟨_,_,hs,z,hz,hr⟩ := h
  have hsub := supp_mono hX hY
  have hno : ¬ Mark X Y D := by
    intro hmark
    obtain ⟨h1,h2⟩ := opt X Y ⟨hx,hy,hsub.trans hs,hmark⟩
    obtain ⟨hb,ha⟩ := h2 (le_antisymm h1 gain)
    have := card_le_card hY
    have := ha (by omega)
    omega
  by_cases hd : supp X Y ⊆ D
  · have hcos := kemperman (card_pos.mp (show 0 < X.card by omega))
      (card_pos.mp (show 0 < Y.card by omega)) hd hm
    unfold score at big gain
    omega
  obtain ⟨w, hw, hwd⟩ := not_subset.mp hd
  have htwo : ∀ u ∈ supp X Y, u ∉ D → 2 ≤ rep A B u := by
    intro u hu hud
    have hpos := rep_pos.mpr hu
    have hne : rep X Y u ≠ 1 := fun e => hno ⟨u,hud,e⟩
    have := rep_mono_sub hX hY u
    omega
  have hsum := two_support hsub htwo hw hwd
  have hs1 := scherk (rep_pos.mp (show 0 < rep A B z by omega))
  have hs2 := scherk hw
  have hmono := rep_mono_sub hX hY w
  unfold score at big
  omega

private theorem thin_lines (h : admissible M D A B) (opt : Best M D A B)
    (hm : Bound D m) (hm2 : 2 ≤ m) (big : 2 * (m : ℤ) < score A B D) :
    (∀ a ∈ A, outside {a} B D ≤ 1) ∧ (∀ b ∈ B, outside A {b} D ≤ 1) := by
  have ha := h.1
  have hb := h.2.1
  have hne : ¬(A.card = 2 ∨ B.card = 2) := by
    intro he
    have := score_two (D := D) he
    omega
  constructor
  · intro a hmem
    by_contra! hbad
    have hsize := card_erase_of_mem hmem
    have he := outside_erase_row (B := B) (D := D) hmem
    exact no_deletion h opt hm hm2 big (erase_subset a A) (Subset.refl B)
      (by omega) hb (by omega) (by unfold score; omega)
  · intro b hmem
    by_contra! hbad
    have hsize := card_erase_of_mem hmem
    have he := outside_erase_col (A := A) (D := D) hmem
    exact no_deletion h opt hm hm2 big (Subset.refl A) (erase_subset b B)
      ha (by omega) (by omega) (by unfold score; omega)

/-- There must be a second point in the intersection of the marked row
and column. The two lines with their marked cell removed lie in D. -/
private theorem find_shift (ha : a ∈ A) (hb : b ∈ B) (hd : a * b ∉ D)
    (hrow : outside {a} B D ≤ 1) (hcol : outside A {b} D ≤ 1)
    (big : 4 < score A B D) :
    ∃ x : G, x ≠ 1 ∧ a * x ∈ A ∧ x * b ∈ B := by
  rw [outside_row] at hrow
  rw [outside_col] at hcol
  let U := rt (A.erase a) b
  let V := (B.erase b).image (fun y => a * y)
  have hu : U ⊆ D := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨hne,hm⟩ := mem_erase.mp hu
    by_contra h
    exact hne (card_le_one.mp hcol _ (mem_filter.mpr ⟨hm,h⟩) _ (mem_filter.mpr ⟨ha,hd⟩))
  have hv : V ⊆ D := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨hne,hm⟩ := mem_erase.mp hv
    by_contra h
    exact hne (card_le_one.mp hrow _ (mem_filter.mpr ⟨hm,h⟩) _ (mem_filter.mpr ⟨hb,hd⟩))
  have hne : (U ∩ V).Nonempty := by
    apply card_pos.mp
    have hcup := card_le_card (union_subset hu hv)
    have hi := card_union_add_card_inter U V
    have cu : U.card = A.card - 1 := (card_rt _ _).trans (card_erase_of_mem ha)
    have cv : V.card = B.card - 1 :=
      (card_image_of_injective _ (fun _ _ e => mul_left_cancel e)).trans (card_erase_of_mem hb)
    unfold score at big
    omega
  obtain ⟨w,hw⟩ := hne
  obtain ⟨h1,h2⟩ := mem_inter.mp hw
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h1
  obtain ⟨v,hv,he⟩ := mem_image.mp h2
  obtain ⟨hne,hu⟩ := mem_erase.mp hu
  refine ⟨a⁻¹ * u, ?_, by simpa using hu, ?_⟩
  · intro heq
    exact hne (by simpa using congrArg (fun z => a * z) heq)
  · rw [mul_assoc, ← he, inv_mul_cancel_left]
    exact (mem_erase.mp hv).2

private theorem finish_transform (h : admissible M D A B) (opt : Best M D A B)
    (rows : ∀ a ∈ A, outside {a} B D ≤ 1) (cols : ∀ b ∈ B, outside A {b} D ≤ 1)
    (big : 4 < score A B D) : False := by
  obtain ⟨hA,hB,hM,z,hd,hr⟩ := h
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_supp.mp (rep_pos.mp (show 0 < rep A B z by omega))
  obtain ⟨x,hx,hax,hxb⟩ := find_shift ha hb hd (rows a ha) (cols b hb) big
  have hmp := rep_pos.mpr (plus_mem ha hb hax hxb)
  have hmq := rep_pos.mpr (minus_mem ha hb hax hxb)
  have htot := rep_transform A B x (a * b)
  have hsm : (B ∩ lt B x).card < B.card := by
    have hnot : x⁻¹ * b ∉ B := by
      intro hc
      have he := rep_unique ha hb hax hc (by simp [mul_assoc]) hr
      have : a * 1 = a * x := by simpa using he
      exact hx (mul_left_cancel this).symm
    have hlt : x⁻¹ * b ∈ lt B x := mem_lt.mpr (by simp [hb])
    rw [← card_lt B x] -- compare with the translated factor
    exact card_lt_card ⟨inter_subset_right, fun hs => hnot (mem_inter.mp (hs hlt)).1⟩
  have hp : score (A ∪ rt A x) (B ∩ lt B x) D < score A B D := by
    have hc := card_pos.mpr (show (B ∩ lt B x).Nonempty from
      ⟨b,mem_inter.mpr ⟨hb,mem_lt.mpr hxb⟩⟩)
    by_cases he : (B ∩ lt B x).card = 1
    · exact lt_of_le_of_lt (score_P_single cols he) big
    have hsize : A.card ≤ (A ∪ rt A x).card := card_le_card subset_union_left
    obtain ⟨hle,htie⟩ := opt (A ∪ rt A x) (B ∩ lt B x)
      ⟨by omega, by omega, (plus_supp A B x).trans hM, a * b, hd, by omega⟩
    exact lt_of_le_of_ne hle (fun heq => (Nat.not_le_of_lt hsm) (htie heq).1)
  have hq : score (A ∩ rt A x) (B ∪ lt B x) D ≤ score A B D := by
    have hc := card_pos.mpr (show (A ∩ rt A x).Nonempty from
      ⟨a * x,mem_inter.mpr ⟨hax,mem_rt.mpr (by simp [ha])⟩⟩)
    by_cases he : (A ∩ rt A x).card = 1
    · exact (score_Q_single rows he).trans big.le
    have hsize : B.card ≤ (B ∪ lt B x).card := card_le_card subset_union_left
    exact (opt (A ∩ rt A x) (B ∪ lt B x)
      ⟨by omega, by omega, (minus_supp A B x).trans hM, a * b, hd, by omega⟩).1
  have h1 := rt_sum A x
  have h2 := lt_sum B x
  have h3 := outside_transform A B D x
  unfold score at hp hq
  omega

theorem fixed_set (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (hmark : Mark A B D)
    (hm2 : 2 ≤ m) (hm : Bound D m) : score A B D ≤ 2 * (m : ℤ) := by
  let S := supp A B
  have h0 : admissible S D A B := ⟨ha,hb,Subset.refl _,hmark⟩
  have hbound : ∀ X Y, admissible S D X Y → score X Y D ≤ 4 * (S.card : ℤ) := by
    intro X Y h
    obtain ⟨hx,hy,hs,_⟩ := h
    have h1 := card_le_supp_left (A := X) (card_pos.mp (show 0 < Y.card by omega))
    have h2 := card_le_supp_right (B := Y) (card_pos.mp (show 0 < X.card by omega))
    have h3 := card_le_card hs
    unfold score
    omega
  obtain ⟨X,Y,h,opt⟩ := extreme (admissible S D) (fun X Y => score X Y D)
    hbound ⟨A,B,h0⟩
  refine (opt A B h0).1.trans ?_
  by_contra! big
  obtain ⟨hr,hc⟩ := thin_lines h opt hm hm2 big
  exact finish_transform h opt hr hc (by omega)

end Hamidoune
