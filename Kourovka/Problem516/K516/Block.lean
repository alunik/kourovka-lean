import K516.Wreath

/-! Faithful complex representations for the three-coordinate semidirect product. -/

noncomputable section
namespace K516

namespace W

variable {A V : Type} [Group A] [AddCommGroup V] [Module ℂ V]

/-- Rotate the three input vectors, then apply the corresponding base operators.
Each block has an extra scalar so that rotation is visible even when `V` is zero. -/
private def block (r : A →* Module.End ℂ V) :
    W A →* Module.End ℂ (Fin 3 → V × ℂ) where
  toFun g :=
    { toFun := fun v i =>
        (r (g.left i) (v (i + g.right.toAdd)).1, (v (i + g.right.toAdd)).2)
      map_add' := by
        intro v w
        funext i
        simp
      map_smul' := by
        intro c v
        funext i
        simp }
  map_one' := by
    apply LinearMap.ext
    intro v
    funext i
    change (r 1 (v (i + 0)).1, (v (i + 0)).2) = v i
    rw [map_one, add_zero]
    rfl
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro v
    funext i
    change (r (g.left i * h.left (i + g.right.toAdd))
      (v (i + (g.right.toAdd + h.right.toAdd))).1,
       (v (i + (g.right.toAdd + h.right.toAdd))).2) =
      (r (g.left i) (r (h.left (i + g.right.toAdd))
        (v (i + g.right.toAdd + h.right.toAdd)).1),
       (v (i + g.right.toAdd + h.right.toAdd)).2)
    rw [map_mul, add_assoc]
    rfl

private theorem block_injective {r : A →* Module.End ℂ V} (hr : Function.Injective r) :
    Function.Injective (block r) := by
  intro g h he
  apply SemidirectProduct.ext
  · funext i
    apply hr
    apply LinearMap.ext
    intro v
    exact congrArg (fun f : Module.End ℂ (Fin 3 → V × ℂ) =>
      (f (fun _ => (v, 0)) i).1) he
  · have hs := congrArg (fun f : Module.End ℂ (Fin 3 → V × ℂ) =>
      (f (fun i => (0, if i = g.right.toAdd then 1 else 0)) 0).2) he
    change (if 0 + g.right.toAdd = g.right.toAdd then (1 : ℂ) else 0) =
      (if 0 + h.right.toAdd = g.right.toAdd then 1 else 0) at hs
    apply Multiplicative.toAdd.injective
    by_contra hn
    simp [Ne.symm hn] at hs

end W

theorem ComplexLinear.w {A : Type} [Group A] (h : ComplexLinear A) :
    ComplexLinear (W A) := by
  obtain ⟨n, ρ, hρ⟩ := h
  let r := (Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp ρ)
  have hr : Function.Injective r :=
    Units.val_injective.comp (Matrix.GeneralLinearGroup.toLin.injective.comp hρ)
  let b := Module.finBasis ℂ (Fin 3 → (Fin n → ℂ) × ℂ)
  let e := (Matrix.GeneralLinearGroup.toLin' b).symm
  refine ⟨_, e.toMonoidHom.comp (W.block r).toHomUnits, e.injective.comp ?_⟩
  intro g k he
  exact W.block_injective hr (congrArg Units.val he)

end K516
