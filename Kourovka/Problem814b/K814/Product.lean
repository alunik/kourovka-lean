import K814.Extension

namespace K814

/-- The integral direct factor contributes only central elements to the
kernel of a finitely generated subgroup's projection. -/
theorem ln_int {G : Type} [Group G] (h : LN G) : LN (G × Multiplicative ℤ) := by
  let : IsMulTorsionFree G := h.1
  refine ⟨inferInstance, ?_⟩
  intro S hS
  let f := (MonoidHom.fst G (Multiplicative ℤ)).comp S.subtype
  let : Group.FG S := hS
  let : Group.IsNilpotent f.range :=
    h.2 f.range (Group.fg_of_surjective f.rangeRestrict_surjective)
  apply Subgroup.isNilpotent_of_ker_le_center f.rangeRestrict
  intro x hx
  have he : x.val.1 = 1 :=
    congrArg (fun z : f.range => z.val) (show f.rangeRestrict x = 1 from hx)
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply Subtype.ext
  apply Prod.ext
  · change y.val.1 * x.val.1 = x.val.1 * y.val.1
    rw [he, one_mul, mul_one]
  · exact mul_comm y.val.2 x.val.2

/-- The infinite cyclic group has only one level above the identity. -/
theorem int_series : ISeries (fun x y : Multiplicative ℤ => x = 1 ∨ y ≠ 1) := by
  constructor
  · exact fun x => em (x = 1)
  · intro x y z hxy hyz
    exact hxy.elim Or.inl (fun hy => Or.inr (hyz.resolve_left hy))
  · intro x y
    by_cases hx : x = 1
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  · exact fun _ => Or.inl rfl
  · exact fun _ h => h.resolve_right (not_not.mpr rfl)
  · intro x y z hx hy
    by_cases hz : z = 1
    · exact Or.inl (by simp [hx.resolve_right (not_not.mpr hz),
        hy.resolve_right (not_not.mpr hz)])
    · exact Or.inr hz
  · intro x
    by_cases hx : x = 1
    · exact Or.inl (by simp [hx])
    · exact Or.inr hx
  · intro x n hn
    by_cases hx : x = 1
    · exact Or.inl hx
    · exact Or.inr (fun h => hx ((pow_eq_one_iff_left hn.ne').mp h))
  · intro x y hx h
    exact h.resolve_left hx (by rw [mul_comm x y, mul_inv_cancel_right, mul_inv_cancel])
  · intro x y hx hxy _
    have hy : y ≠ 1 := hxy.resolve_left hx
    refine ⟨y.toAdd, -x.toAdd, hy, neg_ne_zero.mpr (show x.toAdd ≠ 0 from hx), ?_⟩
    intro h
    apply h.resolve_left hx
    apply Multiplicative.toAdd.injective
    simp [mul_comm]

end K814
