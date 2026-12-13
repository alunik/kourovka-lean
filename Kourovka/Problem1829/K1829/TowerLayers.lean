import K1829.ProjectBase

set_option autoImplicit false

namespace K1829.Tower
open SemidirectProduct Projection
variable {W X L : Type} [Group W] [Group X] [Group L]
  (b : X →* MulAut W) (i : L →* X)

def inside : L →* W ⋊[b] X := inr.comp i

theorem inside_inj (hi : Function.Injective i) : Function.Injective (inside b i) :=
  SemidirectProduct.inr_injective.comp hi

def topNormalizer : Subgroup (W ⋊[b] X) :=
  Subgroup.normalizer ((inside b i).range : Set (W ⋊[b] X))

theorem inside_mem (x : W ⋊[b] X) :
    x ∈ (inside b i).range ↔ x.left = 1 ∧ x.right ∈ i.range := by
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨rfl, l, rfl⟩
  · rintro ⟨hx,l,hl⟩
    exact ⟨l, SemidirectProduct.ext hx.symm hl⟩

theorem inr_mem_topNormalizer (hn : i.range.Normal) (x : X) :
    inr x ∈ topNormalizer b i := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro z
  rw [inside_mem, inside_mem]
  have hx : x ∈ Subgroup.normalizer (i.range : Set X) := by
    rw [Subgroup.normalizer_eq_top]
    exact Subgroup.mem_top _
  simp only [mul_left, mul_right, inv_left, inv_right, left_inr, right_inr,
    inv_one, map_one, one_mul, mul_one]
  exact and_congr (by rw [map_eq_one_iff _ (MulEquiv.injective _)])
    (Subgroup.mem_normalizer_iff.mp hx z.right)

theorem inl_mem_topNormalizer (w : W) :
    inl w ∈ topNormalizer b i ↔ ∀ l, b (i l) w = w := by
  constructor
  · intro hw l
    have hz := (Subgroup.mem_normalizer_iff.mp hw (inside b i l)).mp ⟨l, rfl⟩
    have hz' := ((inside_mem b i _).mp hz).1
    change ((inl w : W ⋊[b] X) * inr (i l) * (inl w)⁻¹).left = 1 at hz'
    simp only [mul_left, mul_right, left_inl, left_inr, right_inl, right_inr, inv_left,
      map_one, MulAut.one_apply, one_mul, mul_one, inv_one, map_inv, mul_inv_eq_one] at hz'
    exact hz'.symm
  · intro hw
    apply Subgroup.mem_normalizer_iff.mpr
    intro z
    rw [inside_mem, inside_mem]
    simp only [mul_left, mul_right, left_inl, right_inl, inv_left, inv_right, one_mul,
      mul_one, map_one, inv_one, MulAut.one_apply, map_inv]
    constructor
    · rintro ⟨he, l, hl⟩
      exact ⟨by rw [he, ← hl, hw, mul_one, mul_inv_cancel], l, hl⟩
    · rintro ⟨he, l, hl⟩
      rw [← hl, hw] at he
      have : w * z.left = w := mul_inv_eq_one.mp he
      exact ⟨mul_left_cancel (this.trans (mul_one _).symm), l, hl⟩

theorem mem_topNormalizer (hn : i.range.Normal) (x : W ⋊[b] X) :
    x ∈ topNormalizer b i ↔ ∀ l, b (i l) x.left = x.left := by
  have hr := inr_mem_topNormalizer b i hn x.right
  have h := (topNormalizer b i).mul_mem_cancel_right hr (y := inl x.left)
  rw [inl_left_mul_inr_right] at h
  exact h.trans (inl_mem_topNormalizer b i x.left)

theorem push_inj (hi : Function.Injective i) : Function.Injective (push b i) := by
  intro g h e
  exact SemidirectProduct.ext (congrArg (fun z : W ⋊[b] X => z.left) e) (hi (congrArg (fun z : W ⋊[b] X => z.right) e))

theorem range_push :
    (push b i).range = i.range.comap rightHom := by
  apply Subgroup.ext
  intro g
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.right,rfl⟩
  · rintro ⟨l,hl⟩
    exact ⟨⟨g.left,l⟩, SemidirectProduct.ext rfl hl⟩

theorem normal_push (hn : i.range.Normal) : (push b i).range.Normal := by
  rw [range_push]
  exact Subgroup.normal_comap _

theorem inside_le : (inside b i).range ≤ (push b i).range := by
  rintro _ ⟨l,rfl⟩
  exact ⟨inr l,rfl⟩

theorem relIndex_inside [Finite W] [Finite L] (hi : Function.Injective i) :
    (inside b i).range.relIndex (push b i).range = Nat.card W := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := L))
  have hcard := (inside b i).range.relIndex_mul_card (push b i).range
  rw [inf_eq_left.mpr (inside_le b i),
      ← Nat.card_congr (MonoidHom.ofInjective (inside_inj b i hi)).toEquiv,
      ← Nat.card_congr (MonoidHom.ofInjective (push_inj b i hi)).toEquiv,
      SemidirectProduct.card] at hcard
  exact hcard

theorem no_dvd_inside [Finite W] [Finite L] (hi : Function.Injective i)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hW : IsPGroup q W) :
    ¬p ∣ (inside b i).range.relIndex (push b i).range := by
  rw [relIndex_inside b i hi, ← index_inr (b.comp i)]
  exact prime_not_index hp hq hne _ hW

end K1829.Tower
