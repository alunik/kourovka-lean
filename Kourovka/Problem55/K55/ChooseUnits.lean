import K55.Reduction
import K55.Unipotent
import K55.LaurentPure
import K55.LaurentFlag

/-! The action on the multiplicative group of the chosen generators of a field factor. -/

noncomputable section
namespace K55.Factor

variable {B K V : Type} [CommGroup B] [Field K] [AddCommGroup V] [Module K V]
  (D : Factor B K V)

theorem range_fg [Group.FG B] : Group.FG D.j.range :=
  Group.fg_of_surjective D.j.rangeRestrict_surjective

private def unitMap (g : D.L) : D.j.range →* D.j.range where
  toFun u := ⟨Units.map (D.σ g).toMonoidHom u.val, by
    obtain ⟨b,hb⟩ := u.property
    refine ⟨D.ρ g.val b, Units.ext ?_⟩
    change (D.j (D.ρ g.val b)).val = D.σ g u.val.val
    rw [← hb, D.gen]⟩
  map_one' := Subtype.ext (map_one (Units.map (D.σ g).toMonoidHom))
  map_mul' u v := Subtype.ext (map_mul (Units.map (D.σ g).toMonoidHom) u.val v.val)

private lemma unitMap_val (g : D.L) (u : D.j.range) :
    (D.unitMap g u).val.val = D.σ g u.val.val := rfl

private lemma unitMap_one (u : D.j.range) : D.unitMap 1 u = u := by
  apply Subtype.ext
  apply Units.ext
  rw [unitMap_val,map_one]
  rfl

private lemma unitMap_mul (g h : D.L) (u : D.j.range) :
    D.unitMap (g*h) u = D.unitMap g (D.unitMap h u) := by
  apply Subtype.ext
  apply Units.ext
  rw [unitMap_val,unitMap_val,unitMap_val,map_mul]
  rfl

def unitAction : D.L →* MulAut D.j.range where
  toFun g := {
    toFun := D.unitMap g
    invFun := D.unitMap g⁻¹
    left_inv := fun u => by rw [← D.unitMap_mul, inv_mul_cancel, D.unitMap_one]
    right_inv := fun u => by rw [← D.unitMap_mul, mul_inv_cancel, D.unitMap_one]
    map_mul' := map_mul (D.unitMap g) }
  map_one' := MulEquiv.ext D.unitMap_one
  map_mul' g h := MulEquiv.ext (D.unitMap_mul g h)

theorem unitAction_val (g : D.L) (u : D.j.range) :
    (D.unitAction g u).val.val = D.σ g u.val.val := rfl

theorem unitAction_gen (g : D.L) (b : B) :
    D.j.rangeRestrict (D.ρ g.val b) = D.unitAction g (D.j.rangeRestrict b) :=
  Subtype.ext (Units.ext (D.gen g b).symm)

def zAction (z : D.L) : Unit → MulAut D.j.range := fun _ => D.unitAction z

def xyAction (x y : D.L) : Bool → MulAut D.j.range
  | false => D.unitAction x
  | true => D.unitAction y

theorem diff_range {ι : Type} (r d : ℕ)
    (hu : ∀ b, Laurent.diff (fun h : H => D.ρ (Γ.ι (h^r))) IsOfFinOrder d b)
    (g : ι → D.L) (j : ι → H) (he : ∀ i, Γ.ι ((j i)^r) = (g i).val) (a : D.j.range) :
    Laurent.diff (fun i => D.unitAction (g i)) IsOfFinOrder d a := by
  obtain ⟨b,rfl⟩ := D.j.rangeRestrict_surjective a
  refine Laurent.diff_map D.j.rangeRestrict j ?_ ?_ (hu b)
  · intro i b
    rw [he]
    exact D.unitAction_gen (g i) b
  · intro b hb
    obtain ⟨k,hk,h⟩ := hb.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,by rw [← map_pow,h,map_one]⟩

end K55.Factor
