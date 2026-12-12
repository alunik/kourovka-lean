import Bergman.Obstruction

/-! A quotient of a subgroup of the fifth power violating the law. -/
set_option autoImplicit false
namespace Bergman
open scoped commutatorElement

def B : Subgroup (F → G) where
  carrier := {f | ∃ a b : F, ∀ t, (f t).a = a + b*t}
  one_mem' := ⟨0,0,fun t => by simp⟩
  mul_mem' := by
    rintro x y ⟨a,b,h⟩ ⟨c,d,g⟩
    exact ⟨a+c, b+d, fun t => by simp only [Pi.mul_apply,G.mul_a,h,g]; ring⟩
  inv_mem' := by
    rintro x ⟨a,b,h⟩
    exact ⟨-a, -b, fun t => by simp only [Pi.inv_apply,G.inv_a,h]; ring⟩

def N : Subgroup B where
  carrier := {f | ∃ m n p : F, ∀ t : F,
    f.val t = G.mk 0 0 (m*t^2) (n*t^2+p*t^3)}
  one_mem' := by
    refine ⟨0,0,0,fun t => ?_⟩
    change (1 : G) = _
    ext <;> simp
  mul_mem' := by
    rintro x y ⟨a,b,c,h⟩ ⟨d,e,f,g⟩
    refine ⟨a+d,b+e,c+f,fun t => ?_⟩
    change x.val t * y.val t = _
    rw [h,g]
    ext <;> simp <;> ring
  inv_mem' := by
    rintro x ⟨a,b,c,h⟩
    refine ⟨-a,-b,-c,fun t => ?_⟩
    change (x.val t)⁻¹ = _
    rw [h]
    ext <;> simp; ring

instance normalN : N.Normal where
  conj_mem := by
    rintro x ⟨m,n,p,h⟩ g
    obtain ⟨a,b,hg⟩ : ∃ a b : F, ∀ t, (g.val t).a = a + b*t := g.property
    refine ⟨m,n + 2*a*m,p + 2*b*m,fun t => ?_⟩
    change g.val t * x.val t * (g.val t)⁻¹ = _
    rw [h]
    ext <;> simp [hg] <;> ring

abbrev T := B ⧸ N
def q : B →* T := QuotientGroup.mk' N
theorem q_one (z : B) : q z = 1 ↔ z ∈ N := QuotientGroup.eq_one_iff z

namespace Witness

def x : B := ⟨fun _ => ⟨1,0,0,0⟩, 1,0,fun t => by simp⟩
def h : B := ⟨fun t => ⟨t,0,0,0⟩, 0,1,fun t => by simp⟩
-- The two remaining entries of the written witness are squared to avoid fractions.
def y : B := ⟨fun _ => ⟨0,2,0,0⟩, 0,0,fun t => by simp⟩
def k : B := ⟨fun t => ⟨0,2*t,-t,0⟩, 0,0,fun t => by simp⟩

private theorem xh : ⁅x,h⁆ = 1 := by
  apply Subtype.ext
  funext t
  change ⁅G.mk 1 0 0 0, G.mk t 0 0 0⁆ = (1 : G)
  ext <;> simp [G.det, G.br_d]

private theorem hk : ⁅h,k⁆ ∈ N := by
  refine ⟨2,-2,2,fun t => ?_⟩
  change ⁅G.mk t 0 0 0, G.mk 0 (2*t) (-t) 0⁆ = _
  ext <;> simp [G.det, G.br_d] <;> ring

private theorem hyxk : ⁅h,y⁆ * ⁅x,k⁆⁻¹ ∈ N := by
  refine ⟨0,2,0,fun t => ?_⟩
  change ⁅G.mk t 0 0 0, G.mk 0 2 0 0⁆ * ⁅G.mk 1 0 0 0, G.mk 0 (2*t) (-t) 0⁆⁻¹ = _
  ext <;> simp [G.det, G.br_d] <;> ring

private theorem outside : ⁅x,⁅x,k⁆⁆ ∉ N := by
  rintro ⟨m,n,p,he⟩
  have e (t : F) : 4*t = n*t^2 + p*t^3 := by
    have eq := congrArg G.d (he t)
    change (⁅G.mk 1 0 0 0,⁅G.mk 1 0 0 0,G.mk 0 (2*t) (-t) 0⁆⁆).d = n*t^2 + p*t^3 at eq
    rw [← eq]
    simp [G.br_d,G.det]
    ring
  -- This linear combination kills t² and t³, but not 4t.
  have bad : (24 : F) = 0 := by
    linear_combination 6 * e 1 - 2 * e (-1) - e 2
  exact (by decide : (24 : F) ≠ 0) bad

theorem failure : ¬ Law T := by
  intro L
  apply outside
  rw [← q_one, map_commutatorElement, map_commutatorElement]
  apply L (q x) (q h) (q y) (q k)
  · rw [← map_commutatorElement, xh, map_one]
  · rw [← map_commutatorElement, q_one]
    exact hk
  · rw [← map_commutatorElement, ← map_commutatorElement, ← mul_inv_eq_one,
      ← map_inv, ← map_mul, q_one]
    exact hyxk
end Witness
end Bergman
