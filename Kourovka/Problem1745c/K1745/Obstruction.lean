import K1745.Base

/-! The power test is preserved under conjugation in the stabilizer of the
coordinate hyperplane. -/
namespace K1745

private theorem cancel_left (x : G) (v : V) : x (x⁻¹ v) = v :=
  x.apply_symm_apply v

def block : Subgroup G where
  carrier := {x | Pres x}
  one_mem' := by show Pres 1; intro; rfl
  mul_mem' := by
    intro x y hx hy v
    exact (hx (y v)).trans (hy v)
  inv_mem' := by
    intro x hx v
    have e := hx (x⁻¹ v)
    rw [cancel_left] at e
    exact e.symm

private theorem good_conj {x y : G} (hx : Pres x) (hy : Good y) :
    Good (x * y * x⁻¹) := by
  rcases hy with h | ⟨c,h⟩
  · left
    rw [conj_pow, h, mul_one, mul_inv_cancel]
  · right
    refine ⟨c, ?_⟩
    intro v hv
    have e : (x⁻¹ v) 5 = 0 := (hx (x⁻¹ v)).mp (by rw [cancel_left]; exact hv)
    rw [conj_pow, LinearEquiv.mul_apply, LinearEquiv.mul_apply, h _ e,
      map_smul, cancel_left]

theorem avoid {J : Subgroup G} (hp : ∀ y ∈ J, Pres y)
    (hg : ∀ y ∈ J, Good y) {a g : G}
    (hz : Pres (g⁻¹ * a * g)) (hb : ¬ Good (g⁻¹ * a * g)) :
    ∀ x ∈ J ⊔ (Subgroup.zpowers a).map (MulAut.conj (g⁻¹)).toMonoidHom,
      ¬ (((Subgroup.zpowers a).map (MulAut.conj (g⁻¹)).toMonoidHom).map
        (MulAut.conj (x⁻¹)).toMonoidHom ≤ J) := by
  let L := (Subgroup.zpowers a).map (MulAut.conj (g⁻¹)).toMonoidHom
  have hL : L ≤ block := by
    apply Subgroup.map_le_iff_le_comap.mpr
    apply Subgroup.zpowers_le.mpr
    change Pres (g⁻¹ * a * (g⁻¹)⁻¹)
    rwa [inv_inv]
  have hB : J ⊔ L ≤ block := sup_le (fun {_} hy => hp _ hy) hL
  have hzL : g⁻¹ * a * g ∈ L := by
    exact Subgroup.mem_map.mpr ⟨a, Subgroup.mem_zpowers a,
      show g⁻¹ * a * (g⁻¹)⁻¹ = g⁻¹ * a * g by rw [inv_inv]⟩
  intro x hx h
  have hy : x⁻¹ * (g⁻¹ * a * g) * x ∈ J := by
    apply h
    exact Subgroup.mem_map.mpr ⟨_, hzL,
      show x⁻¹ * (g⁻¹ * a * g) * (x⁻¹)⁻¹ = _ by rw [inv_inv]⟩
  have result := good_conj (x := x) (hB hx) (hg _ hy)
  rw [← mul_assoc x _ x, mul_inv_cancel_left, mul_assoc, mul_inv_cancel, mul_one] at result
  exact hb result

end K1745
