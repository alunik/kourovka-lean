import K937.QuadDV

/-! Lifting a group action to the quadratic extension. -/

namespace K937.Quad

open QuadraticAlgebra

variable {F : DV} {H E : Type} [Group H] [Group E] (A : Act F H) (p : E →* H)
  {a : F.K} (b : E → F.K)

def shift (g : E) (x : Q F a) : Q F a :=
  ⟨A.ρ (p g) x.re + A.ρ (p g) x.im * b g, A.ρ (p g) x.im⟩

variable (hb : ∀ g h, b (g*h) = b g + A.ρ (p g) (b h))
  (hc : ∀ g, A.ρ (p g) a + a = b g ^ 2 + b g)

include hb in
theorem shift_one (x : Q F a) : shift A p b 1 x = x := by
  have h := hb 1 1
  rw [one_mul, map_one, map_one] at h
  change b 1 = b 1 + b 1 at h
  rw [F.twice] at h
  unfold shift
  rw [map_one, map_one, h, mul_zero, add_zero]
  rfl

include hb in
theorem shift_comp (g h : E) (x : Q F a) :
    shift A p b (g*h) x = shift A p b g (shift A p b h x) := by
  unfold shift
  rw [hb, map_mul, map_mul]
  apply QuadraticAlgebra.ext
  · change A.ρ (p g) (A.ρ (p h) x.re) + A.ρ (p g) (A.ρ (p h) x.im) *
      (b g + A.ρ (p g) (b h)) =
      A.ρ (p g) (A.ρ (p h) x.re + A.ρ (p h) x.im * b h) +
      A.ρ (p g) (A.ρ (p h) x.im) * b g
    rw [map_add, map_mul]
    ring
  · rfl

include hc in
theorem shift_mul (g : E) (x y : Q F a) :
    shift A p b g (x*y) = shift A p b g x * shift A p b g y := by
  have h : A.ρ (p g) a = (b g ^ 2 - b g) + a := by
    rw [CharTwo.sub_eq_add, CharTwo.eq_add_iff_add_eq]
    exact hc g
  apply QuadraticAlgebra.ext
  · simp only [shift, re_mul, im_mul, one_mul, map_add, map_mul, h]
    ring
  · simp only [shift, im_mul, one_mul, map_add, map_mul]
    rw [← CharTwo.neg_eq (A.ρ (p g) y.im * b g)]
    ring

include hc in
theorem norm_shift (g : E) (x : Q F a) :
    (shift A p b g x).norm = A.ρ (p g) x.norm := by
  have h := CharTwo.add_eq_iff_eq_add.mp (hc g)
  simp only [norm_formula, shift, map_add, map_mul, CharTwo.add_mul_self, h]
  ring

def liftHom : E →* (Q F a ≃+* Q F a) where
  toFun g := {
    toFun := shift A p b g
    invFun := shift A p b g⁻¹
    left_inv := fun x => by
      rw [← shift_comp A p b hb, inv_mul_cancel, shift_one A p b hb]
    right_inv := fun x => by
      rw [← shift_comp A p b hb, mul_inv_cancel, shift_one A p b hb]
    map_mul' := shift_mul A p b hc g
    map_add' := fun x y => by
      apply QuadraticAlgebra.ext
      · simp only [shift, re_add, im_add, map_add]
        ring
      · exact map_add (A.ρ (p g)) x.im y.im
  }
  map_one' := RingEquiv.ext (shift_one A p b hb)
  map_mul' := fun g h => RingEquiv.ext (shift_comp A p b hb g h)

theorem lift_injective (hf : ∀ g, p g = 1 → b g = 0 → g = 1) :
    Function.Injective (liftHom A p b hb hc) := by
  refine (injective_iff_map_eq_one _).mpr ?_
  intro g hg
  have hx (x : Q F a) : shift A p b g x = x :=
    DFunLike.congr_fun hg x
  apply hf g
  · apply A.inj
    rw [map_one]
    apply RingEquiv.ext
    intro t
    have h := congrArg QuadraticAlgebra.re (hx ⟨t,0⟩)
    change A.ρ (p g) t + A.ρ (p g) 0 * b g = t at h
    rw [map_zero, zero_mul, add_zero] at h
    exact h
  · have h := congrArg QuadraticAlgebra.re (hx ⟨0,1⟩)
    change A.ρ (p g) 0 + A.ρ (p g) 1 * b g = 0 at h
    rwa [map_zero, map_one, one_mul, zero_add] at h

end K937.Quad

namespace K937

open Quad

/-- A quadratic extension whose norm intertwines both actions and is
additive to precision r on the ball of valuation at least -r. -/
theorem quadLift {F : DV} {H E : Type} [Group H] [Group E] [Finite H] [Finite E]
    (A : Act F H) (p : E →* H) (_hp : Function.Surjective p) (_hk : Nat.card p.ker = 2)
    (r : ℤ) (hr : 1 ≤ r) (a : F.K) (b : E → F.K) (ha : a ≠ 0)
    (hm : F.v a < -(8*r)) (ho : Odd (F.v a))
    (hb : ∀ g h, b (g*h) = b g + A.ρ (p g) (b h))
    (hc : ∀ g, A.ρ (p g) a + a = b g ^ 2 + b g)
    (hf : ∀ g, p g = 1 → b g = 0 → g = 1) :
    ∃ (L : DV) (B : Act L E) (N : L.K →*₀ F.K),
      (∀ x, x ≠ 0 → F.v (N x) = L.v x) ∧
      (∀ g x, N (B.ρ g x) = A.ρ (p g) (N x)) ∧
      (∀ x y, L.Ge x (-r) → L.Ge y (-r) → F.Ge (N (x+y) - (N x + N y)) r) := by
  have hn : F.v a < 0 := by omega
  let B : Act (extDV ha hn ho) E := {
    ρ := liftHom A p b hb hc
    iso := fun g x => (congrArg F.v (norm_shift A p b hc g x)).trans (A.iso (p g) _)
    inj := lift_injective A p b hb hc hf
  }
  exact ⟨extDV ha hn ho, B, normHom, fun _ _ => rfl, norm_shift A p b hc,
    fun _ _ => defect_ge ha hr hm ho⟩

end K937
