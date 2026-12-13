import K1829.TowerLayers

set_option autoImplicit false

namespace K1829.Tower
open SemidirectProduct Projection

variable {W X L : Type} [Group W] [Group X] [Group L]
  (b : X →* MulAut W) (i : L →* X)

def fixed : Subgroup W where
  carrier := { w | ∀ l, b (i l) w = w }
  one_mem' _ := map_one _
  mul_mem' := by
    intro w z hw hz l
    rw [map_mul, hw l, hz l]
  inv_mem' := by
    intro w hw l
    rw [map_inv, hw l]

theorem stable (hn : i.range.Normal) (x : X) (w : fixed b i) :
    b x w.val ∈ fixed b i := by
  intro l
  have hconj : x⁻¹ * i l * x ∈ i.range := by
    simpa using hn.conj_mem (i l) (show i l ∈ i.range from ⟨l, rfl⟩) x⁻¹
  obtain ⟨k,hk⟩ := hconj
  have he : i l * x = x * i k := by
    rw [hk, ← mul_assoc, mul_inv_cancel_left]
  rw [← MulAut.mul_apply, ← map_mul, he, map_mul, MulAut.mul_apply, w.property k]

def actionOnFixed (hn : i.range.Normal) : X →* MulAut (fixed b i) where
  toFun x :=
    { toFun w := ⟨b x w.val, stable b i hn x w⟩
      invFun w := ⟨b x⁻¹ w.val, stable b i hn x⁻¹ w⟩
      left_inv w := by
        apply Subtype.ext
        change b x⁻¹ (b x w.val) = w.val
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
      right_inv w := by
        apply Subtype.ext
        change b x (b x⁻¹ w.val) = w.val
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      map_mul' w z := Subtype.ext (map_mul (b x) w.val z.val) }
  map_one' := by
    apply DFunLike.ext
    intro w
    apply Subtype.ext
    change b 1 w.val = w.val
    rw [map_one, MulAut.one_apply]
  map_mul' := by
    intro x y
    apply DFunLike.ext
    intro w
    apply Subtype.ext
    change b (x*y) w.val = b x (b y w.val)
    rw [map_mul, MulAut.mul_apply]

variable {V R : Type} [Group V] [Group R]
  (φ : R →* MulAut V) (d : (V ⋊[φ] R) →* MulAut W)

theorem inl_normal : (inl : V →* V ⋊[φ] R).range.Normal := by
  rw [range_inl_eq_ker_rightHom]
  infer_instance

abbrev restricted : R →* MulAut (fixed d inl) :=
  (actionOnFixed d inl (inl_normal φ)).comp inr

theorem through_R (x : V ⋊[φ] R) (w : fixed d inl) :
    d x w.val = (restricted φ d x.right w).val := by
  have h := stable d inl (inl_normal φ) (inr x.right) w
  calc
    d x w.val = d (inl x.left * inr x.right) w.val := by rw [inl_left_mul_inr_right]
    _ = _ := by rw [map_mul, MulAut.mul_apply, h x.left]; rfl

def fixedEmbed :
    (fixed d inl ⋊[(restricted φ d).comp rightHom] (V ⋊[φ] R)) →*
      W ⋊[d] (V ⋊[φ] R) where
  toFun z := ⟨z.left.val,z.right⟩
  map_one' := rfl
  map_mul' z t := by
    apply SemidirectProduct.ext
    · change z.left.val * (restricted φ d z.right.right t.left).val =
          z.left.val * d z.right t.left.val
      rw [through_R]
    · rfl

theorem fixedEmbed_injective : Function.Injective (fixedEmbed φ d) := by
  intro z t e
  apply SemidirectProduct.ext
  · exact Subtype.ext (congrArg (fun g : W ⋊[d] (V ⋊[φ] R) => g.left) e)
  · exact congrArg (fun g : W ⋊[d] (V ⋊[φ] R) => g.right) e

theorem fixedEmbed_range : (fixedEmbed φ d).range = topNormalizer d inl := by
  apply Subgroup.ext
  intro g
  rw [mem_topNormalizer d inl (inl_normal φ)]
  constructor
  · rintro ⟨z,rfl⟩
    exact z.left.property
  · intro hg
    exact ⟨⟨⟨g.left,hg⟩,g.right⟩, rfl⟩

end K1829.Tower
