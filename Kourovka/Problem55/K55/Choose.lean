import K55.ChooseUnits
import K55.InitialArray

/-! Choosing powers simultaneously for the component, the fixed groups and the filtration. -/

noncomputable section

namespace K55.Factor
open Laurent

variable {B K V : Type} [CommGroup B] [Field K] [AddCommGroup V] [Module K V]
  (D : Factor B K V)
  {m : ℕ} {x y z : D.L} (hx : x.val = Γ.X^m)
  (hy : y.val = Γ.Y^m) (hz : z.val = Γ.Z^(m*m))

include hx hy hz in
theorem fixed_xy_le_z : fixed (D.xyAction x y) ≤ fixed (D.zAction z) := by
  intro a ha
  have hx' : D.unitAction x a = a := mem_fixed.mp ha false
  have hy' : D.unitAction y a = a := mem_fixed.mp ha true
  have e : y*x = z*(x*y) := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul,hx,hy,hz,swap m]
  have he := congrArg (fun g => D.unitAction g a) e
  simp only [map_mul, MulAut.mul_apply, hx', hy'] at he
  exact mem_fixed.mpr fun _ => he.symm

include hx hy hz in
theorem fixed_z_stable : ∀ i, ∀ a ∈ fixed (D.zAction z),
    D.xyAction x y i a ∈ fixed (D.zAction z) := by
  intro i a ha
  have hz' : D.unitAction z a = a := mem_fixed.mp ha ()
  have h (g : D.L) (e : Commute z g) : D.unitAction g a ∈ fixed (D.zAction z) := by
    apply mem_fixed.mpr
    intro _
    change D.unitAction z (D.unitAction g a) = _
    rw [← MulAut.mul_apply, (e.map D.unitAction).eq, MulAut.mul_apply, hz']
  cases i
  · apply h x
    show z*x = x*z
    apply Subtype.ext
    simp only [Subgroup.coe_mul, hx, hz]
    exact (Γ.Z_X.pow_pow _ _).eq
  · apply h y
    show z*y = y*z
    apply Subtype.ext
    simp only [Subgroup.coe_mul, hy, hz]
    exact (Γ.Z_Y.pow_pow _ _).eq

private lemma pure_fixed {U ι : Type} [CommGroup U] (f : ι → MulAut U)
    (hp : ∀ i u, IsOfFinOrder (f i u / u) → f i u = u) : (fixed f).PowSaturated := by
  intro n u hu
  by_cases hn : n = 0
  · exact Or.inl hn
  refine Or.inr (mem_fixed.mpr fun i => hp i u ?_)
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨n,Nat.pos_of_ne_zero hn,?_⟩
  rw [div_pow,← map_pow,mem_fixed.mp hu i,div_eq_one]

private lemma common_powers :
    ∃ p : ℕ, 0 < p ∧ ∃ x y z : D.L,
      x.val = Γ.X^p ∧ y.val = Γ.Y^p ∧ z.val = Γ.Z^(p*p) := by
  obtain ⟨a,ha,ha'⟩ := D.xpow
  obtain ⟨b,hb,hb'⟩ := D.ypow
  let p := a*b
  have hx : Γ.X^p ∈ D.L := by
    rw [show p = a*b by rfl,pow_mul]
    exact D.L.pow_mem ha' b
  have hy : Γ.Y^p ∈ D.L := by
    rw [show p = b*a by exact Nat.mul_comm a b,pow_mul]
    exact D.L.pow_mem hb' a
  have hz : Γ.Z^(p*p) ∈ D.L := by
    have h := D.L.mul_mem (D.L.mul_mem hy hx) (D.L.inv_mem (D.L.mul_mem hx hy))
    rwa [swap p,mul_inv_cancel_right] at h
  exact ⟨p,Nat.mul_pos ha hb,⟨_,hx⟩,⟨_,hy⟩,⟨_,hz⟩,rfl,rfl,rfl⟩

/-- The same powers give the two pure fixed groups and both difference bounds. -/
theorem choose_powers [Group.FG B] :
    ∃ m : ℕ, 0 < m ∧ ∃ x y z : D.L,
      x.val = Γ.X^m ∧ y.val = Γ.Y^m ∧ z.val = Γ.Z^(m*m) ∧
      (fixed (D.zAction z)).PowSaturated ∧ (fixed (D.xyAction x y)).PowSaturated ∧
      (∃ d : ℕ, ∀ u, diff (D.zAction z) IsOfFinOrder d u) ∧
      (∃ d : ℕ, ∀ u, diff (D.xyAction x y) IsOfFinOrder d u) := by
  have : Group.FG D.j.range := D.range_fg
  obtain ⟨p,hp,x₀,y₀,z₀,hx₀,hy₀,hz₀⟩ := D.common_powers
  obtain ⟨s,hs,hs'⟩ := uniform_pure D.j.range
  obtain ⟨r,d,hr,hu⟩ := Unipotent.virtual_unipotence_fg D.ρ
  let m := p*(s*r)
  let x := x₀^(s*r)
  let y := y₀^(s*r)
  let z := z₀^(s*(r*(s*r)))
  have hx : x.val = Γ.X^m := by rw [show x = x₀^(s*r) by rfl, Subgroup.coe_pow,hx₀,← pow_mul]
  have hy : y.val = Γ.Y^m := by rw [show y = y₀^(s*r) by rfl, Subgroup.coe_pow,hy₀,← pow_mul]
  have hz : z.val = Γ.Z^(m*m) := by
    rw [show z = z₀^(s*(r*(s*r))) by rfl,Subgroup.coe_pow,hz₀,← pow_mul]
    congr 1
    unfold m
    ring
  refine ⟨m, Nat.mul_pos hp (Nat.mul_pos hs hr), x,y,z,hx,hy,hz,?_,?_,⟨d,?_⟩,⟨d,?_⟩⟩
  · apply pure_fixed
    intro i u
    change IsOfFinOrder (D.unitAction (z₀^(s*(r*(s*r)))) u / u) →
      D.unitAction (z₀^(s*(r*(s*r)))) u = u
    rw [map_pow]
    exact hs' _ _ _
  · apply pure_fixed
    intro i u
    cases i
    · change IsOfFinOrder (D.unitAction (x₀^(s*r)) u / u) → D.unitAction (x₀^(s*r)) u = u
      rw [map_pow]
      exact hs' _ _ _
    · change IsOfFinOrder (D.unitAction (y₀^(s*r)) u / u) → D.unitAction (y₀^(s*r)) u = u
      rw [map_pow]
      exact hs' _ _ _
  · refine D.diff_range r d hu (fun _ : Unit => z) (fun _ => H.Z^(m*(p*s))) ?_
    intro _
    rw [hz,map_pow,map_pow,← Γ.Z,← pow_mul]
    congr 1
    unfold m
    ring
  · let g : Bool → D.L := fun i => if i then y else x
    let j : Bool → H := fun i => if i then H.Y^(p*s) else H.X^(p*s)
    have he : ∀ i, Γ.ι ((j i)^r) = (g i).val := by
      intro i
      cases i
      · change Γ.ι ((H.X^(p*s))^r) = x.val
        rw [hx,map_pow,map_pow,← Γ.X,← pow_mul,Nat.mul_assoc]
      · change Γ.ι ((H.Y^(p*s))^r) = y.val
        rw [hy,map_pow,map_pow,← Γ.Y,← pow_mul,Nat.mul_assoc]
    have he' : D.xyAction x y = (fun i => D.unitAction (g i)) := by
      funext i
      cases i <;> rfl
    rw [he']
    exact D.diff_range r d hu g j he

end K55.Factor
