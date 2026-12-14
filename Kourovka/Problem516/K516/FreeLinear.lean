import K516.Linear

/-! The free group of rank two embeds into a free product of two linear cyclic groups. -/

noncomputable section
namespace K516

private abbrev Z := Multiplicative ℤ

/-- Use the one-dimensional representation sending the integer k to 2^k. -/
private theorem complexLinear_Z : ComplexLinear Z := by
  let f : Z →* ℂ :=
    { toFun := fun k => ((2 : ℝ) ^ k.toAdd : ℝ)
      map_one' := by
        change (((2 : ℝ) ^ (0 : ℤ) : ℝ) : ℂ) = 1
        simp
      map_mul' := by
        intro a b
        change (((2 : ℝ) ^ (a.toAdd + b.toAdd) : ℝ) : ℂ) = _
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), Complex.ofReal_mul] }
  have hf : Function.Injective f :=
    Complex.ofReal_injective.comp
      ((zpow_right_strictMono₀ (by norm_num : 1 < (2 : ℝ))).injective.comp
        Multiplicative.toAdd.injective)
  refine ⟨1, (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp f.toHomUnits, ?_⟩
  intro a b he
  have hd := congrArg Matrix.GeneralLinearGroup.det he
  simp only [MonoidHom.comp_apply, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
    pow_one] at hd
  exact hf (congrArg Units.val hd)

private def powers (z : F) : Z →* F where
  toFun k := z ^ k.toAdd
  map_one' := zpow_zero _
  map_mul' a b := zpow_add z a.toAdd b.toAdd

/-- Sending the generators to the two cyclic factors admits a left inverse. -/
theorem complexLinear_F : ComplexLinear F := by
  let i : F →* CP Z Z := FreeGroup.lift (fun b : Bool =>
    if b then CP.right Z Z (Multiplicative.ofAdd 1) else CP.left Z Z (Multiplicative.ofAdd 1))
  let p : CP Z Z →* F := CP.lift (powers x) (powers y)
  have hid : p.comp i = MonoidHom.id F := by
    apply FreeGroup.ext_hom
    intro b
    cases b <;> simp [i, p, powers, x, y]
  have hi : Function.Injective i :=
    Function.LeftInverse.injective (show Function.LeftInverse p i from
      fun w => DFunLike.congr_fun hid w)
  obtain ⟨n, ρ, hρ⟩ := complexLinear_Z.cp complexLinear_Z
  exact ⟨n, ρ.comp i, hρ.comp hi⟩

end K516
