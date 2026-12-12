import K725.Defs

/-!
The inner permutations act on integer levels, each carrying a copy of the group.
Comparing a step function with its translate by four recovers the left regular
action on a finite interval of levels.
-/

noncomputable section

namespace K725

private def innerRefl (G : Type) (a : ℤ) : Equiv.Perm (ℤ × G) where
  toFun x := (a - x.1, x.2)
  invFun x := (a - x.1, x.2)
  left_inv := by
    rintro ⟨k, x⟩
    exact congrArg (fun n => (n, x)) (show a - (a - k) = k by omega)
  right_inv := by
    rintro ⟨k, x⟩
    exact congrArg (fun n => (n, x)) (show a - (a - k) = k by omega)

private theorem innerRefl_sq (G : Type) (a : ℤ) :
    innerRefl G a * innerRefl G a = 1 := by
  apply Equiv.ext
  rintro ⟨k, x⟩
  exact congrArg (fun n => (n, x)) (show a - (a - k) = k by omega)

private def innerShift (G : Type) (a : ℤ) : Equiv.Perm (ℤ × G) where
  toFun x := (x.1 + a, x.2)
  invFun x := (x.1 - a, x.2)
  left_inv := by
    rintro ⟨k, x⟩
    exact congrArg (fun n => (n, x)) (add_sub_cancel_right k a)
  right_inv := by
    rintro ⟨k, x⟩
    exact congrArg (fun n => (n, x)) (sub_add_cancel k a)

private theorem inner_double_bracket (G : Type) :
    bracket (bracket (innerRefl G 0) (innerRefl G (-1))) (innerRefl G (-1)) =
      innerShift G 4 := by
  have h : bracket (innerRefl G 0) (innerRefl G (-1)) = innerShift G 2 := by
    apply Equiv.ext
    rintro ⟨k, x⟩
    exact congrArg (fun n => (n, x)) (show 0 - (-1 - (0 - (-1 - k))) = k + 2 by omega)
  rw [h]
  apply Equiv.ext
  rintro ⟨k, x⟩
  exact congrArg (fun n => (n, x)) (show -1 - ((-1 - k) - 2) + 2 = k + 4 by omega)

variable {G : Type} [Group G]

private def innerMul (s : ℤ → G) : Equiv.Perm (ℤ × G) where
  toFun x := (x.1, s x.1 * x.2)
  invFun x := (x.1, (s x.1)⁻¹ * x.2)
  left_inv := by
    rintro ⟨k, x⟩
    exact congrArg (Prod.mk k) (inv_mul_cancel_left (s k) x)
  right_inv := by
    rintro ⟨k, x⟩
    exact congrArg (Prod.mk k) (mul_inv_cancel_left (s k) x)

private def innerStep (g : G) (k : ℤ) : G :=
  if 2 ≤ k then g else if k < -2 then g⁻¹ else 1

private def innerWindow (g : G) (k : ℤ) : G :=
  if -2 ≤ k ∧ k < 6 then g else 1

private theorem innerStep_reflect (g : G) (k : ℤ) :
    innerStep g (-1 - k) = (innerStep g k)⁻¹ := by
  unfold innerStep
  split_ifs <;> first | omega | simp

private theorem innerStep_diff (g : G) (k : ℤ) :
    innerStep g k * (innerStep g (k - 4))⁻¹ = innerWindow g k := by
  unfold innerStep innerWindow
  split_ifs <;> first | omega | simp

private theorem innerData_sq (g : G) :
    (innerMul (innerStep g) * innerRefl G (-1)) *
      (innerMul (innerStep g) * innerRefl G (-1)) = 1 := by
  apply Equiv.ext
  rintro ⟨k, x⟩
  change (-1 - (-1 - k), innerStep g (-1 - (-1 - k)) * (innerStep g (-1 - k) * x)) =
    (k, x)
  rw [show -1 - (-1 - k) = k by omega, innerStep_reflect, mul_inv_cancel_left]

private def innerEmbed (G : Type) [Group G] : G →* Equiv.Perm (ℤ × G) where
  toFun g := innerMul (innerWindow g)
  map_one' := by
    apply Equiv.ext
    rintro ⟨k, x⟩
    change (k, innerWindow (1 : G) k * x) = (k, x)
    simp [innerWindow]
  map_mul' := by
    intro g h
    apply Equiv.ext
    rintro ⟨k, x⟩
    change (k, innerWindow (g * h) k * x) = (k, innerWindow g k * (innerWindow h k * x))
    by_cases hk : -2 ≤ k ∧ k < 6 <;> simp [innerWindow, hk, mul_assoc]

private theorem innerEmbed_injective : Function.Injective (innerEmbed G) := by
  intro g h e
  have he := congrArg (fun f : Equiv.Perm (ℤ × G) => (f (0, 1)).2) e
  change innerWindow g 0 * 1 = innerWindow h 0 * 1 at he
  simpa [innerWindow] using he

private theorem inner_read (g : G) :
    bracket (innerMul (innerStep g)) (innerShift G 4) = innerEmbed G g := by
  apply Equiv.ext
  rintro ⟨k, x⟩
  change (k - 4 + 4, innerStep g (k - 4 + 4) * ((innerStep g (k - 4))⁻¹ * x)) =
    (k, innerWindow g k * x)
  rw [sub_add_cancel, ← mul_assoc, innerStep_diff]

/-- Three involutions, with the third varying in the group, recover an embedded copy
of the group by a fixed word. -/
theorem inner_exists (G : Type) [Group G] :
    ∃ (p q : Equiv.Perm (ℤ × G)) (d : G → Equiv.Perm (ℤ × G))
      (j : G →* Equiv.Perm (ℤ × G)),
      Function.Injective j ∧ p * p = 1 ∧ q * q = 1 ∧ (∀ g, d g * d g = 1) ∧
        ∀ g, bracket (d g * q) (bracket (bracket p q) q) = j g := by
  refine ⟨innerRefl G 0, innerRefl G (-1), fun g => innerMul (innerStep g) * innerRefl G (-1),
    innerEmbed G, innerEmbed_injective, innerRefl_sq G 0, innerRefl_sq G (-1),
    innerData_sq, ?_⟩
  intro g
  rw [mul_assoc, innerRefl_sq, mul_one, inner_double_bracket, inner_read]

end K725
