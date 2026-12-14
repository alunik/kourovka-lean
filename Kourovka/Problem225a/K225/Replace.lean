import K225.Defs

/-! Simultaneous replacement of signs on the conjugates of a single subgroup. -/

set_option autoImplicit false
namespace K225

variable {G : Type*} [Group G]

namespace Replacement

variable {P D R : Set G} {H J : Subgroup G} {f : G → ℝ}

/-- A conjugation-invariant semigroup avoiding the identity. -/
private structure Part (S : Set G) : Prop where
  one : (1 : G) ∉ S
  mul : ∀ {x y}, x ∈ S → y ∈ S → x * y ∈ S
  conj : ∀ (g : G) {x}, x ∈ S → MulAut.conj g x ∈ S

private def opposite (S : Set G) : Set G := {x | x⁻¹ ∈ S}

private theorem opposite_part (hd : Part D) : Part (opposite D) where
  one := by
    change (1 : G)⁻¹ ∉ D
    rw [inv_one]
    exact hd.one
  mul := by
    intro x y hx hy
    show (x * y)⁻¹ ∈ D
    rw [mul_inv_rev]
    exact hd.mul hy hx
  conj := by
    intro g x hx
    show (MulAut.conj g x)⁻¹ ∈ D
    rw [← map_inv]
    exact hd.conj g hx

/-- For a mixed product, its inverse cannot be in either part.
This is the positive-triple argument, grouped by the repeated part. -/
private theorem combine (hd : Part D) (hr : Part R)
    (apart : ∀ {x : G}, x ∈ D → x⁻¹ ∉ R)
    (cover : ∀ {x : G}, x ≠ 1 → x ∈ D ∪ R ∨ x⁻¹ ∈ D ∪ R) :
    Cone (D ∪ R) := by
  have ci : ∀ (g : G) {x}, x ∈ D ∪ R → MulAut.conj g x ∈ D ∪ R := by
    intro g x hx
    exact Or.imp (hd.conj g) (hr.conj g) hx
  have mix : ∀ {x y : G}, x ∈ D → y ∈ R → x * y ∈ D ∪ R := by
    intro x y hx hy
    have hne : x * y ≠ 1 := by
      intro e
      apply apart hx
      rwa [inv_eq_of_mul_eq_one_right e]
    rcases cover hne with h | h | h
    · exact h
    · have hi : y⁻¹ ∈ D := by
        simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one] using hd.mul h hx
      exact False.elim (apart hi (by rwa [inv_inv]))
    · have hi : x⁻¹ ∈ R := by
        simpa only [mul_inv_rev, mul_inv_cancel_left] using hr.mul hy h
      exact False.elim (apart hx hi)
  refine ⟨fun h => Or.elim h hd.one hr.one, ?_, ci, cover⟩
  rintro x y (hx | hx) (hy | hy)
  · exact Or.inl (hd.mul hx hy)
  · exact mix hx hy
  · simpa only [MulAut.conj_apply, ← mul_assoc, mul_inv_cancel_right] using ci x (mix hy hx)
  · exact Or.inr (hr.mul hx hy)

/-- Old positives which have no nonzero sign prescribed in either direction. -/
private def retained (P D : Set G) : Set G :=
  {x | x ∈ P ∧ x ∉ D ∧ x⁻¹ ∉ D}

private theorem realize (hp : Cone P) (hd : Part D) (hr : Part (retained P D)) :
    ∃ A B : Set G, Cone A ∧ Cone B ∧ D = A \ B := by
  have cov : ∀ {x : G}, x ≠ 1 → x ∈ D ∨ x⁻¹ ∈ D ∨
      x ∈ retained P D ∨ x⁻¹ ∈ retained P D := by
    intro x hn
    by_cases h : x ∈ D
    · exact Or.inl h
    by_cases hi : x⁻¹ ∈ D
    · exact Or.inr (Or.inl hi)
    refine Or.inr (Or.inr ?_)
    rcases hp.total hn with hx | hx
    · exact Or.inl ⟨hx, h, hi⟩
    · exact Or.inr ⟨hx, hi, by rwa [inv_inv]⟩
  refine ⟨D ∪ retained P D, opposite D ∪ retained P D, combine hd hr ?_ ?_,
    combine (opposite_part hd) hr ?_ ?_, ?_⟩
  · intro x hx hi
    exact hi.2.2 (by rwa [inv_inv])
  · intro x hn
    rcases cov hn with hx | hx | hx | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr (Or.inr hx)
  · intro x hx hi
    exact hi.2.1 hx
  · intro x hn
    rcases cov hn with hx | hx | hx | hx
    · exact Or.inr (Or.inl (show (x⁻¹)⁻¹ ∈ D by rwa [inv_inv]))
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr (Or.inr hx)
  · ext x
    constructor
    · intro hx
      refine ⟨Or.inl hx, ?_⟩
      rintro (hi | hrx)
      · exact hd.one (by simpa only [mul_inv_cancel] using hd.mul hx (show x⁻¹ ∈ D from hi))
      · exact hrx.2.1 hx
    · rintro ⟨hx | hx, hn⟩
      · exact hx
      · exact False.elim (hn (Or.inr hx))

private theorem no_inv (hp : Cone P) {x : G} (hx : x ∈ P) : x⁻¹ ∉ P := by
  intro hi
  exact hp.one (by simpa only [mul_inv_cancel] using hp.mul hx hi)

private theorem translate_compatible (hp : Cone P) (hc : Compatible P H) (g : G) :
    Compatible P (translate H g) := by
  intro x hx ho y hy
  have h : MulAut.conj g x * MulAut.conj g y ∈ P :=
    hc _ (hp.conj g hx) ho (MulAut.conj g y) hy
  rw [← map_mul] at h
  have hi := hp.conj g⁻¹ h
  rwa [map_inv, MulAut.inv_apply_self] at hi

private theorem positive_outsider (hp : Cone P) (h : ¬ H ≤ J) :
    ∃ x : G, x ∈ P ∧ x ∈ H ∧ x ∉ J := by
  by_contra hn
  apply h
  intro x hx
  by_contra ho
  have hne : x ≠ 1 := fun e => ho (e.symm ▸ J.one_mem)
  rcases hp.total hne with hx' | hi
  · exact hn ⟨x, hx', hx, ho⟩
  · exact hn ⟨x⁻¹, hi, H.inv_mem hx, fun hj => ho (J.inv_mem_iff.mp hj)⟩

private theorem comparable (hp : Cone P) (hh : Compatible P H) (hj : Compatible P J) :
    H ≤ J ∨ J ≤ H := by
  by_cases h : H ≤ J
  · exact Or.inl h
  right
  by_contra hn
  obtain ⟨x, hx, hxh, hxj⟩ := positive_outsider hp h
  obtain ⟨y, hy, hyj, hyh⟩ := positive_outsider hp hn
  apply no_inv hp (hj x hx hxj _ (J.inv_mem hyj))
  rw [mul_inv_rev, inv_inv]
  exact hh y hy hyh _ (H.inv_mem hxh)

private theorem factors (hp : Cone P) (hc : Compatible P H)
    {x y : G} (hx : x ∈ P) (hy : y ∈ P) (hxy : x * y ∈ H) : x ∈ H ∧ y ∈ H := by
  have hyh : y ∈ H := by
    by_contra ho
    apply no_inv hp hx
    simpa only [mul_inv_rev, mul_inv_cancel_left] using hc y hy ho _ (H.inv_mem hxy)
  exact ⟨(H.mul_mem_cancel_right hyh).mp hxy, hyh⟩

private theorem conj_shift (g k x : G) :
    MulAut.conj (g * k⁻¹) (MulAut.conj k x) = MulAut.conj g x := by
  rw [map_mul, map_inv, MulAut.mul_apply, MulAut.inv_apply_self]

/-- Moving to a larger translate either annihilates the character value or,
for equal translates, preserves its sign by normalizer invariance. -/
private theorem transfer (he : eligible H f) {g k x : G}
    (h : translate H g ≤ translate H k)
    (hx : x ∈ translate H g) (hpos : 0 < f (MulAut.conj g x)) :
    0 ≤ f (MulAut.conj k x) := by
  have sub : translate H (g * k⁻¹) ≤ H := by
    intro y hy
    change MulAut.conj (g * k⁻¹) y ∈ H at hy
    rw [map_mul, MulAut.mul_apply] at hy
    have hh : MulAut.conj k (MulAut.conj k⁻¹ y) ∈ H := h hy
    rwa [map_inv, MulAut.apply_inv_self] at hh
  have hm : MulAut.conj k x ∈ translate H (g * k⁻¹) := by
    change MulAut.conj (g * k⁻¹) (MulAut.conj k x) ∈ H
    rw [conj_shift]
    exact hx
  rcases lt_or_eq_of_le sub with hlt | heq
  · exact (he.2.2.1 _ hlt _ hm).ge
  · apply le_of_lt
    apply (he.2.2.2 _ heq (MulAut.conj k x) (h hx)).mp
    rwa [conj_shift]

private theorem char_one (he : eligible H f) : f 1 = 0 := by
  have h := he.1 _ H.one_mem _ H.one_mem
  rw [one_mul] at h
  exact (add_left_cancel (show f 1 + f 1 = f 1 + 0 by rw [← h, add_zero]))

private theorem sat_part (hp : Cone P) (hc : Compatible P H) (he : eligible H f) :
    Part (saturation H f) where
  one := by
    rintro ⟨g, _, hg⟩
    rw [map_one, char_one he] at hg
    exact lt_irrefl _ hg
  mul := by
    rintro x y ⟨g, hx, hxpos⟩ ⟨k, hy, hypos⟩
    rcases comparable hp (translate_compatible hp hc g) (translate_compatible hp hc k)
      with h | h
    · refine ⟨k, (translate H k).mul_mem (h hx) hy, ?_⟩
      rw [map_mul, he.1 (MulAut.conj k x) (h hx) (MulAut.conj k y) hy]
      exact add_pos_of_nonneg_of_pos (transfer he h hx hxpos) hypos
    · refine ⟨g, (translate H g).mul_mem hx (h hy), ?_⟩
      rw [map_mul, he.1 (MulAut.conj g x) hx (MulAut.conj g y) (h hy)]
      exact add_pos_of_pos_of_nonneg hxpos (transfer he h hy hypos)
  conj := by
    rintro k x ⟨g, hx, hxpos⟩
    refine ⟨g * k⁻¹, ?_, ?_⟩
    · change MulAut.conj (g * k⁻¹) (MulAut.conj k x) ∈ H
      rw [conj_shift]
      exact hx
    · rwa [conj_shift]

private theorem char_inv (he : eligible H f) {x g : G} (hx : x ∈ translate H g) :
    f (MulAut.conj g x⁻¹) = - f (MulAut.conj g x) := by
  rw [map_inv]
  apply add_eq_zero_iff_eq_neg.mp
  change MulAut.conj g x ∈ H at hx
  rw [← he.1 _ (H.inv_mem hx) _ hx, inv_mul_cancel, char_one he]

private theorem retained_iff (he : eligible H f) {x : G} :
    x ∈ retained P (saturation H f) ↔
      x ∈ P ∧ ∀ g, x ∈ translate H g → f (MulAut.conj g x) = 0 := by
  constructor
  · rintro ⟨hx, hpos, hneg⟩
    refine ⟨hx, fun g hg => le_antisymm ?_ ?_⟩
    · exact le_of_not_gt (fun h => hpos ⟨g, hg, h⟩)
    · apply le_of_not_gt
      intro h
      apply hneg
      refine ⟨g, (translate H g).inv_mem hg, ?_⟩
      rwa [char_inv he hg, neg_pos]
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_, ?_⟩
    · rintro ⟨g, hg, hp⟩
      exact (h g hg).not_gt hp
    · rintro ⟨g, hg, hp⟩
      have hm := (translate H g).inv_mem_iff.mp hg
      rw [char_inv he hm, h g hm, neg_zero] at hp
      exact lt_irrefl _ hp

/-- When the product of two old positives lies in a translate, convexity
puts both factors there. Hence two unchanged positives remain unchanged. -/
private theorem retained_part (hp : Cone P) (hc : Compatible P H) (he : eligible H f) :
    Part (retained P (saturation H f)) where
  one := fun h => hp.one h.1
  mul := by
    intro x y hx hy
    rw [retained_iff he] at hx hy ⊢
    refine ⟨hp.mul hx.1 hy.1, ?_⟩
    intro g hg
    obtain ⟨h₁, h₂⟩ := factors hp (translate_compatible hp hc g) hx.1 hy.1 hg
    rw [map_mul, he.1 (MulAut.conj g x) h₁ (MulAut.conj g y) h₂,
      hx.2 g h₁, hy.2 g h₂, add_zero]
  conj := by
    intro k x hx
    rw [retained_iff he] at hx ⊢
    refine ⟨hp.conj k hx.1, ?_⟩
    intro g hg
    change MulAut.conj g (MulAut.conj k x) ∈ H at hg
    rw [← MulAut.mul_apply, ← map_mul] at hg ⊢
    exact hx.2 (g * k) hg

end Replacement

open Replacement in
/-- Replace exactly the nonzero character signs in all conjugate subgroups
at once, keeping the same old signs off these layers in both cones. -/
theorem replace_piece {H : Subgroup G} {P : Set G} {f : G → ℝ}
    (hp : Cone P) (hc : Compatible P H) (he : eligible H f) :
    ∃ A B : Set G, Cone A ∧ Cone B ∧ saturation H f = A \ B :=
  realize hp (sat_part hp hc he) (retained_part hp hc he)

end K225
