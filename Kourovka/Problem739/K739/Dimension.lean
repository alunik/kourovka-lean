import K739.Defs

namespace K739
open Module

/-- Bound the simultaneous nullspace contribution by restricting the source
of the principal map to the range of the averaging map. -/
theorem dim_bound {U : Type} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    (b r d a : U →ₗ[ℚ] U) (h : ∀ y, b y = 0 → r y = 0 → ∃ z, y = d (a z)) :
    finrank ℚ U ≤ finrank ℚ (LinearMap.range b) + finrank ℚ (LinearMap.range r) +
      finrank ℚ (LinearMap.range a) := by
  let L := b.rangeRestrict.prod r.rangeRestrict
  let D := d.comp (LinearMap.range a).subtype
  have hk : LinearMap.ker L ≤ LinearMap.range D := by
    intro y hy
    have hz := LinearMap.mem_ker.mp hy
    have hb : b y = 0 := congrArg (fun z => z.1.val) hz
    have hr : r y = 0 := congrArg (fun z => z.2.val) hz
    obtain ⟨x,hx⟩ := h y hb hr
    exact ⟨a.rangeRestrict x, hx.symm⟩
  have hi := (LinearMap.range L).finrank_le
  rw [Module.finrank_prod] at hi
  rw [← L.finrank_range_add_finrank_ker]
  exact Nat.add_le_add hi ((Submodule.finrank_mono hk).trans D.finrank_range_le)

/-- The three dimensions cannot cover a positive ambient dimension for p ≥ 7. -/
theorem dim_contra {p n i j k : ℕ} (hp : 7 ≤ p) (hn : 0 < n)
    (hi : 2 * i = n) (hj : 3 * j = n) (hk : p * k = n) (he : n ≤ i + j + k) :
    False := by
  have h7 : 7 * k ≤ n := (Nat.mul_le_mul_right k hp).trans_eq hk
  omega

end K739
