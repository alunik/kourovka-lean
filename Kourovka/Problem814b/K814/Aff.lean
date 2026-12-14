import K814.Polynomial

/-! # Triangular polynomial coordinate changes with nonzero diagonal -/

namespace K814

def Aff (f : Vec → Vec) (n : ℕ) : Prop :=
  (∀ i, ∃ a : ℚ, a ≠ 0 ∧ Pol (coords i) (fun x => f x i - a * x i)) ∧
  ∀ i, n < i → ∀ x, f x i = x i

variable {f g : Vec → Vec} {n : ℕ}

theorem Tri.aff (h : Tri f n) : Aff f n := by
  refine ⟨fun i => ⟨1, one_ne_zero, ?_⟩, h.2⟩
  simpa only [one_mul] using h.1 i

theorem Pol.agree {X J : Type} {v : J → X → ℚ} {q : X → ℚ}
    (h : Pol v q) {x y : X} (he : ∀ j, v j x = v j y) : q x = q y := by
  induction h with
  | const _ => rfl
  | var j => exact he j
  | add _ _ ih ik => exact congrArg₂ (· + ·) ih ik
  | mul _ _ ih ik => exact congrArg₂ (· * ·) ih ik

theorem Aff.eqOn (h : Aff f n) {i : ℕ} {x y : Vec}
    (he : ∀ j, i ≤ j → x j = y j) : f x i = f y i := by
  obtain ⟨a, _, hp⟩ := h.1 i
  have eq : f x i - a * x i = f y i - a * y i :=
    hp.agree (x := x) (y := y) (fun j => he j.val j.property.le)
  rw [he i le_rfl] at eq
  exact sub_left_inj.mp eq

end K814
