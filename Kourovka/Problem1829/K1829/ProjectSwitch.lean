import K1829.ProjectBase

set_option autoImplicit false

namespace K1829.Projection
open SemidirectProduct
variable {Q W U : Type} [Group Q] [Group W] [Group U]
  {φ : U →* MulAut Q} {ψ : U →* MulAut W}

/-- The distinguished coordinate of W, with an equivariant inclusion of that coordinate.
The kernel is required to commute with the inclusion. -/
structure Coordinate (φ : U →* MulAut Q) (ψ : U →* MulAut W) where
  e : W →* Q
  s : Q →* W
  hs : ∀ x, e (s x) = x
  heq : ∀ u w, e (ψ u w) = φ u (e w)
  hseq : ∀ u x, s (φ u x) = ψ u (s x)
  hc : ∀ w, e w = 1 → ∀ x, Commute w (s x)

abbrev Double (φ : U →* MulAut Q) (ψ : U →* MulAut W) :=
  Q ⋊[φ.comp (rightHom : W ⋊[ψ] U →* U)] (W ⋊[ψ] U)

namespace Coordinate
variable (a : Coordinate φ ψ)

def rest (w : W) : W := w * (a.s (a.e w))⁻¹

theorem eval_rest (w : W) : a.e (a.rest w) = 1 := by
  rw [rest, map_mul, map_inv, a.hs, mul_inv_cancel]

theorem rest_join (w : W) : a.rest w * a.s (a.e w) = w := by
  rw [rest, inv_mul_cancel_right]

theorem rest_mul (w v : W) : a.rest (w * v) = a.rest w * a.rest v := by
  have hc := (a.hc (a.rest v) (a.eval_rest v) (a.e w)).inv_right.eq
  change (w*v) * (a.s (a.e (w*v)))⁻¹ = (w * (a.s (a.e w))⁻¹) * a.rest v
  rw [map_mul, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc v]
  change w * (a.rest v * (a.s (a.e w))⁻¹) = _
  rw [hc, mul_assoc]

theorem rest_action (u : U) (w : W) : a.rest (ψ u w) = ψ u (a.rest w) := by
  rw [rest, rest, a.heq, a.hseq, map_mul, map_inv]

theorem eval_replace (w : W) (x : Q) : a.e (a.rest w * a.s x) = x := by
  rw [map_mul, a.eval_rest, a.hs, one_mul]

theorem rest_replace (w : W) (x : Q) : a.rest (a.rest w * a.s x) = a.rest w := by
  change a.rest w * a.s x * (a.s (a.e (a.rest w * a.s x)))⁻¹ = _
  rw [a.eval_replace, mul_inv_cancel_right]

theorem replace_mul (w v : W) (x y : Q) (u : U) :
    a.rest (w * ψ u v) * a.s (x * φ u y) =
      (a.rest w * a.s x) * ψ u (a.rest v * a.s y) := by
  have hc := (a.hc (a.rest (ψ u v)) (a.eval_rest _) x).eq
  rw [a.rest_action] at hc
  rw [a.rest_mul, a.rest_action, map_mul a.s, a.hseq, map_mul (ψ u),
    mul_assoc, ← mul_assoc (ψ u (a.rest v)), hc]
  simp only [mul_assoc]

/-- Interchange the extra Q-coordinate and the distinguished one already in W. -/
def swap : Double φ ψ →* Double φ ψ where
  toFun z := ⟨a.e z.right.left, ⟨a.rest z.right.left * a.s z.left, z.right.right⟩⟩
  map_one' := by
    refine SemidirectProduct.ext (map_one a.e) (SemidirectProduct.ext ?_ rfl)
    change a.rest 1 * a.s 1 = 1
    simp only [rest, map_one, inv_one, mul_one]
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ (SemidirectProduct.ext ?_ rfl)
    · change a.e (x.right.left * ψ x.right.right y.right.left) =
        a.e x.right.left * φ x.right.right (a.e y.right.left)
      rw [map_mul, a.heq]
    · exact a.replace_mul _ _ _ _ _

theorem swap_swap (z : Double φ ψ) : a.swap (a.swap z) = z := by
  refine SemidirectProduct.ext (a.eval_replace z.right.left z.left)
    (SemidirectProduct.ext ?_ rfl)
  change a.rest (a.rest z.right.left * a.s z.left) * a.s (a.e z.right.left) = z.right.left
  rw [a.rest_replace, a.rest_join]

theorem swap_bijective : Function.Bijective a.swap :=
  Function.Involutive.bijective a.swap_swap

end Coordinate

def fixed (φ : U →* MulAut Q) : Subgroup Q where
  carrier := {x | ∀ u, φ u x = x}
  one_mem' := fun u => map_one (φ u)
  mul_mem' := by
    intro x y hx hy u
    rw [map_mul, hx u, hy u]
  inv_mem' := by
    intro x hx u
    rw [map_inv, hx u]

def insert (φ : U →* MulAut Q) (ψ : U →* MulAut W) :
    (fixed φ) × (W ⋊[ψ] U) →* Double φ ψ where
  toFun z := ⟨z.1.val,z.2⟩
  map_one' := rfl
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ rfl
    change x.1.val * y.1.val = x.1.val * φ x.2.right y.1.val
    rw [y.1.property x.2.right]

theorem insert_injective (φ : U →* MulAut Q) (ψ : U →* MulAut W) :
    Function.Injective (insert φ ψ) := by
  intro x y he
  exact Prod.ext (Subtype.ext (congrArg SemidirectProduct.left he))
    (congrArg SemidirectProduct.right he)

theorem insert_range (φ : U →* MulAut Q) (ψ : U →* MulAut W) (z : Double φ ψ) :
    (∀ u, φ u z.left = z.left) ↔ ∃ y, insert φ ψ y = z := by
  constructor
  · intro hz
    exact ⟨(⟨z.left,hz⟩,z.right),rfl⟩
  · rintro ⟨y,rfl⟩
    exact y.1.property

end K1829.Projection
