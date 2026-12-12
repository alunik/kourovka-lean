import K937.QuadNorm

namespace K937.Quad

open QuadraticAlgebra

variable {F : DV} {a : F.K}

theorem norm_unit (ha : a ≠ 0) (ho : Odd (F.v a)) :
    ∃ x : Q F a, x ≠ 0 ∧ F.v x.norm = 1 := by
  obtain ⟨k,hk⟩ := ho
  obtain ⟨t, ht, hv⟩ := F.unif
  have ht' := zpow_ne_zero (-k) ht
  refine ⟨⟨0, t ^ (-k)⟩, ?_, ?_⟩
  · intro h
    exact ht' (congrArg QuadraticAlgebra.im h)
  · rw [norm_formula]
    change F.v (0 * 0 + 0 * (t ^ (-k)) + a * (t ^ (-k)) * (t ^ (-k))) = 1
    rw [zero_mul, zero_mul, zero_add, zero_add, F.mul (mul_ne_zero ha ht') ht',
      F.mul ha ht', F.zpow ht, hv, mul_one]
    omega

theorem norm_add_ge (ha : a ≠ 0) (hm : F.v a < 0) (ho : Odd (F.v a))
    {x y : Q F a} {i : ℤ} (hx : F.Ge x.norm i) (hy : F.Ge y.norm i) :
    F.Ge (x+y).norm i := by
  rw [norm_plus]
  exact F.ge_add (F.ge_add hx hy) (F.ge_add (polar_ge ha hm ho hx hy (by omega))
    (polar_ge ha hm ho hy hx (by omega)))

theorem norm_res (ha : a ≠ 0) (hm : F.v a < 0) (ho : Odd (F.v a))
    {x y : Q F a} (hx : x ≠ 0) (hy : y ≠ 0) (he : F.v x.norm = F.v y.norm) :
    x+y = 0 ∨ F.v x.norm < F.v (x+y).norm := by
  by_cases h : x + y = 0
  · exact Or.inl h
  have hx' := F.ge_self x.norm
  have hy' : F.Ge y.norm (F.v x.norm) := Or.inr he.le
  have hs : F.Ge (x.norm + y.norm) (F.v x.norm + 1) :=
    (F.res (norm_ne ha hm ho hx) (norm_ne ha hm ho hy) he).imp_right (by omega)
  have hb : F.Ge (x+y).norm (F.v x.norm + 1) := by
    rw [norm_plus]
    exact F.ge_add hs (F.ge_add (polar_ge ha hm ho hx' hy' (by omega))
      (polar_ge ha hm ho hy' hx' (by omega)))
  exact Or.inr (by have := Or.resolve_left hb (norm_ne ha hm ho h); omega)

noncomputable def extDV (ha : a ≠ 0) (hm : F.v a < 0) (ho : Odd (F.v a)) : DV := by
  letI : Fact (∀ t : F.K, t ^ 2 ≠ a + 1 * t) := ⟨no_root ha hm ho⟩
  letI : CharP (Q F a) 2 := charP_of_injective_algebraMap
    (QuadraticAlgebra.algebraMap_injective (R := F.K) (a := a) (b := 1)) 2
  exact {
    K := Q F a
    v := fun x => F.v x.norm
    mul := by
      intro x y hx hy
      rw [map_mul]
      exact F.mul (norm_ne ha hm ho hx) (norm_ne ha hm ho hy)
    add := by
      intro x y i hx hy
      have hx' : F.Ge x.norm i := hx.imp_left (fun h => by rw [h, QuadraticAlgebra.norm_zero])
      have hy' : F.Ge y.norm i := hy.imp_left (fun h => by rw [h, QuadraticAlgebra.norm_zero])
      exact (norm_add_ge ha hm ho hx' hy').imp_left
        (fun h => Classical.byContradiction (fun hn => norm_ne ha hm ho hn h))
    res := norm_res ha hm ho
    unif := norm_unit ha ho
  }

def normHom : Q F a →*₀ F.K where
  toFun := QuadraticAlgebra.norm
  map_one' := QuadraticAlgebra.norm_one
  map_mul' := map_mul QuadraticAlgebra.norm
  map_zero' := QuadraticAlgebra.norm_zero

theorem defect_ge (ha : a ≠ 0) {r : ℤ} (hr : 1 ≤ r) (hm : F.v a < -(8*r))
    (ho : Odd (F.v a)) {x y : Q F a} (hx : x = 0 ∨ -r ≤ F.v x.norm)
    (hy : y = 0 ∨ -r ≤ F.v y.norm) :
    F.Ge ((x+y).norm - (x.norm + y.norm)) r := by
  have hx' : F.Ge x.norm (-r) := hx.imp_left (fun h => by rw [h, QuadraticAlgebra.norm_zero])
  have hy' : F.Ge y.norm (-r) := hy.imp_left (fun h => by rw [h, QuadraticAlgebra.norm_zero])
  rw [norm_plus, add_sub_cancel_left]
  exact F.ge_add (polar_ge ha (by omega) ho hx' hy' (by omega))
    (polar_ge ha (by omega) ho hy' hx' (by omega))

end K937.Quad
