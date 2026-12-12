import K1252.FiberRank

/-!
An arbitrary right order refining an ordered orbit is the lexicographic lift
of its restriction to the stabilizer. Left monotonicity of the stabilizer
action is only used for the good lift.
-/
set_option autoImplicit false
noncomputable section
namespace K1252.Fiber.Tree

variable {ι D : Type} [LinearOrder D] {X : ι → Perm D} {p : D} (R : Tree X p)

theorem expand_injective : Function.Injective R.expand :=
  Function.LeftInverse.injective (g := R.read p) R.read_expand

theorem expand_range (w : FreeGroup ι) :
    w ∈ Set.range R.expand ↔ walk X p w = p := by
  constructor
  · rintro ⟨u,rfl⟩; exact R.walk_expand u
  · intro hw
    exact ⟨R.read p w, by simpa only [hw, R.root, mul_one] using R.expand_read_root w⟩

variable [LinearOrder (FreeGroup ι)]

def basisOrder : LinearOrder (FreeGroup R.Basis) := LinearOrder.lift' R.expand R.expand_injective

theorem basisOrder_left
    (hl : ∀ g a b : FreeGroup ι, walk X p g = p → walk X p a = p → walk X p b = p →
      a ≤ b → g * a ≤ g * b) :
    letI := R.basisOrder
    MulLeftMono (FreeGroup R.Basis) := by
  letI := R.basisOrder
  constructor
  intro g a b h
  change R.expand a ≤ R.expand b at h
  change R.expand (g*a) ≤ R.expand (g*b)
  rw [map_mul, map_mul]
  exact hl _ _ _ (R.walk_expand g) (R.walk_expand a) (R.walk_expand b) h

variable [MulRightMono (FreeGroup ι)]

theorem basisOrder_right :
    letI := R.basisOrder
    MulRightMono (FreeGroup R.Basis) := by
  letI := R.basisOrder
  constructor
  intro g a b h
  change R.expand a ≤ R.expand b at h
  change R.expand (a*g) ≤ R.expand (b*g)
  rw [map_mul, map_mul]
  exact mul_le_mul_left h _

theorem same_endpoint (u w : FreeGroup ι) (h : walk X p u = walk X p w) :
    R.expand (R.read p u) ≤ R.expand (R.read p w) ↔ u ≤ w := by
  have he : ∀ a b c : FreeGroup ι, a * c ≤ b * c ↔ a ≤ b := by
    intro a b c
    constructor
    · intro hh
      simpa only [inv_mul_cancel_right, mul_inv_cancel_right] using mul_le_mul_left hh c⁻¹
    · exact fun hh => mul_le_mul_left hh _
  rw [← he _ _ (R.rep (walk X p w)), R.expand_read_root]
  rw [← h, R.expand_read_root]

def refinedIso (hm : Monotone (walk X p)) :
    letI := R.basisOrder
    FreeGroup ι ≃o (D ×ₗ FreeGroup R.Basis) := by
  letI := R.basisOrder
  exact {
    toFun := fun w => toLex (R.coords w)
    invFun := fun z => R.coords.symm (ofLex z)
    left_inv := fun w => R.coords.symm_apply_apply w
    right_inv := fun z => congrArg toLex (R.coords.apply_symm_apply (ofLex z))
    map_rel_iff' := by
      intro u w
      change toLex (walk X p u,R.read p u) ≤ toLex (walk X p w,R.read p w) ↔ u ≤ w
      rw [Prod.Lex.toLex_le_toLex']
      change walk X p u ≤ walk X p w ∧
        (walk X p u = walk X p w → R.expand (R.read p u) ≤ R.expand (R.read p w)) ↔ _
      constructor
      · rintro ⟨h,k⟩
        rcases h.eq_or_lt with e | e
        · exact (R.same_endpoint u w e).mp (k e)
        · exact le_of_not_gt fun hgt => e.not_ge (hm hgt.le)
      · exact fun h => ⟨hm h, fun eq => (R.same_endpoint _ _ eq).mpr h⟩ }

theorem refinedIso_apply (hm : Monotone (walk X p)) (w : FreeGroup ι) :
    letI := R.basisOrder
    R.refinedIso hm w = toLex (walk X p w,R.read p w) := rfl

theorem refinedIso_letter (hm : Monotone (walk X p)) (w : FreeGroup ι) (i : ι) :
    letI := R.basisOrder
    letI := R.basisOrder_right
    R.refinedIso hm (w * FreeGroup.of i) =
      act (R.refinedIso hm w) (block X (R.extend (letterAction R.Basis)) i) := by
  letI := R.basisOrder
  letI := R.basisOrder_right
  rw [R.refinedIso_apply, R.refinedIso_apply, act_block, walk_mul, walk_of]
  unfold read
  rw [along_mul, along_of]
  by_cases h : R.OnTree (walk X p w,i)
  · rw [R.extend_on _ h, R.extend_on _ h, mul_one, act_one]
  · rw [show R.extend FreeGroup.of (walk X p w,i) = FreeGroup.of ⟨_,h⟩ from
      R.extend_off FreeGroup.of ⟨_,h⟩,
      show R.extend (letterAction R.Basis) (walk X p w,i) = letterAction R.Basis ⟨_,h⟩ from
      R.extend_off (letterAction R.Basis) ⟨_,h⟩]
    rfl

end K1252.Fiber.Tree
