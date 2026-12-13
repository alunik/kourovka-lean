import K61.Defs

/-! Any finite group embeds as a stage of a separating extension.
Translate the first coordinate of H × Bool and use the second coordinate
to record membership in a subgroup. -/

namespace K61

universe u

variable {H : Type u} [Group H]

private def shift (H : Type u) [Group H] : H →* Equiv.Perm (H × Bool) where
  toFun x := (Equiv.mulLeft x).prodCongr (Equiv.refl Bool)
  map_one' := by
    apply Equiv.ext
    rintro ⟨y, b⟩
    change ((1 : H) * y, b) = (y, b)
    rw [one_mul]
  map_mul' x y := by
    apply Equiv.ext
    rintro ⟨z, b⟩
    change (x * y * z, b) = (x * (y * z), b)
    rw [mul_assoc]

private theorem shift_injective : Function.Injective (shift H) := by
  intro x y h
  have e := congrArg (fun f : Equiv.Perm (H × Bool) => (f (1, false)).1) h
  change x * 1 = y * 1 at e
  simpa using e

private noncomputable def flipOn (A : Subgroup H) (p : H × Bool) : H × Bool := by
  classical
  exact if p.1 ∈ A then (p.1, !p.2) else p

private theorem flipOn_involutive (A : Subgroup H) :
    Function.Involutive (flipOn A) := by
  classical
  rintro ⟨y, b⟩
  by_cases hy : y ∈ A <;> simp [flipOn, hy]

private noncomputable def lamp (A : Subgroup H) : Equiv.Perm (H × Bool) where
  toFun := flipOn A
  invFun := flipOn A
  left_inv := flipOn_involutive A
  right_inv := flipOn_involutive A

private theorem commute_lamp_iff (A : Subgroup H) (x : H) :
    Commute (shift H x) (lamp A) ↔ x ∈ A := by
  classical
  constructor
  · intro h
    have e := congrArg (fun f : Equiv.Perm (H × Bool) => f (1, false)) h.eq
    change shift H x (flipOn A (1, false)) = flipOn A (x * 1, false) at e
    by_contra hx
    simp [flipOn, A.one_mem, hx, shift] at e
  · intro hx
    change shift H x * lamp A = lamp A * shift H x
    apply Equiv.ext
    rintro ⟨y, b⟩
    change shift H x (flipOn A (y, b)) = flipOn A (x * y, b)
    by_cases hy : y ∈ A
    · have hxy := A.mul_mem hx hy
      simp [flipOn, hy, hxy, shift]
    · have hxy : x * y ∉ A := by
        intro h
        exact hy (by simpa using A.mul_mem (A.inv_mem hx) h)
      simp [flipOn, hy, hxy, shift]

/-- Every finite group has a finite extension meeting the separation test. -/
theorem seed (H : Type u) [Group H] [Finite H] :
    ∃ K : Type u, ∃ _ : Group K, Finite K ∧
      ∃ f : H →* K, Function.Injective f ∧ Sep f.range ⊤ := by
  refine ⟨Equiv.Perm (H × Bool), inferInstance, inferInstance,
    shift H, shift_injective, le_top, ?_⟩
  rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
  change shift H y ∉ Subgroup.zpowers (shift H x) at h
  refine ⟨⟨lamp (Subgroup.zpowers x), Subgroup.mem_top _⟩,
    (commute_lamp_iff _ x).mpr (Subgroup.mem_zpowers x), ?_⟩
  intro he
  obtain ⟨n, hn⟩ := (commute_lamp_iff (Subgroup.zpowers x) y).mp he
  apply h
  exact ⟨n, (map_zpow (shift H) x n).symm.trans (congrArg (shift H) hn)⟩

end K61
