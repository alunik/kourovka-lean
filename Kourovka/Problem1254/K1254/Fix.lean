import K1254.Group

/-! The stabilizer of the origin under a given assignment. -/

namespace K1254

/-- A shift with fibre map fixes the point (0,0). -/
def Fix (x : W) : Prop := x.r = 0 ∧ x.f 0 = 0

theorem fix_zero : Fix 0 := ⟨rfl, rfl⟩

variable {x y z : W}

private theorem Fix.add (hx : Fix x) (hy : Fix y) : Fix (x + y) := by
  simp [Fix, hx.1, hx.2, hy.1, hy.2]

private theorem Fix.neg (hx : Fix x) : Fix (-x) := by
  simp [Fix, hx.1, hx.2]

private theorem Fix.sup (hx : Fix x) (hy : Fix y) : Fix (x ⊔ y) := by
  simp [Fix, hx.1, hx.2, hy.1, hy.2]

private theorem Fix.inf (hx : Fix x) (hy : Fix y) : Fix (x ⊓ y) := by
  simp [Fix, hx.1, hx.2, hy.1, hy.2]

private theorem Fix.between (hx : Fix x) (hz : Fix z) (hxy : x ≤ y) (hyz : y ≤ z) :
    Fix y := by
  have hr : y.r = 0 := le_antisymm ((W.r_le hyz).trans hz.1.le) (hx.1.ge.trans (W.r_le hxy))
  have hlo := W.f_le hxy (hx.1.trans hr.symm) 0
  have hhi := W.f_le hyz (hr.trans hz.1.symm) 0
  exact ⟨hr, le_antisymm (hhi.trans hz.2.le) (hx.2.ge.trans hlo)⟩

variable {I : Type}

/-- Stabilization at the origin is convex and closed under both lattice operations. -/
def stab (w : I → W) : CSub (Gr I) := by
  let S : AddSubgroup (Gr I) :=
    { carrier := {t | Fix (t.1 w)}
      zero_mem' := fix_zero
      add_mem' := fun {u v} hu hv => Fix.add (x := u.1 w) (y := v.1 w) hu hv
      neg_mem' := fun {u} hu => Fix.neg (x := u.1 w) hu }
  refine ⟨S, ?_, ?_, ?_⟩
  · exact fun ⦃u v⦄ hu hv => Fix.sup (x := u.1 w) (y := v.1 w) hu hv
  · exact fun ⦃u v⦄ hu hv => Fix.inf (x := u.1 w) (y := v.1 w) hu hv
  · intro u v t hu ht huv hvt
    exact Fix.between (x := u.1 w) (y := v.1 w) (z := t.1 w) hu ht (huv w) (hvt w)

theorem gen_stab (w : I → W) (i : I) (h : 0 ≤ w i) :
    gen i ∈ (stab w).1 ↔ Fix (w i) := by
  change Fix (w i ⊔ 0) ↔ Fix (w i)
  rw [sup_of_le_left h]

end K1254
