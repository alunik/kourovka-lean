import K55.Central
import K55.Choose
import K55.LaurentAssembly
import K55.Statement

/-! Assemble the reduction, powers, fixed field and Laurent induction. -/
set_option autoImplicit false
namespace K55

theorem Factor.impossible {B K V : Type} [CommGroup B] [Group.FG B] [Field K]
    [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D : Factor B K V) (step : OneStep) : False := by
  have := D.range_fg
  obtain ⟨m,hm,x,y,z,hx,hy,hz,hsZ,hsT,hdZ,hdT⟩ := D.choose_powers
  obtain ⟨S,R,hQ,hB,_,H,hc⟩ := Laurent.coefficient_tower
    D.j.range.subtype Subtype.val_injective (D.zAction z) (D.xyAction x y)
    (fun _ => D.σ z) (D.pair x y) (D.centerField z) (D.restrictPair hx hy hz)
    rfl (fun _ a => (D.unitAction_val z a).symm) (by
      intro i a
      cases i
      · exact (D.unitAction_val x a).symm
      · exact (D.unitAction_val y a).symm)
    (fun _ _ => rfl) (D.all_fixed hx hy hz) hsZ hsT
    (D.fixed_xy_le_z hx hy hz) (D.fixed_z_stable hx hy hz) hdZ hdT
    (fun S hS hu => D.frac S hS (fun b => hu (D.j.rangeRestrict b)))
  exact no_bad step H (D.bad m hm x y z hx hy hz (D.centerField z)
    (D.center_iff z) (D.restrictPair hx hy hz) (fun _ => rfl) (fun _ => rfl)
    (D.commute_pair hx hy hz) S R H hQ (fun b => hB (D.j.rangeRestrict b)) hc)

theorem counterexample_of_step (step : OneStep) : Question := by
  obtain ⟨f,hf,hker⟩ := G.abelianByPolycyclic
  refine ⟨G,inferInstance,G.fg,⟨Γ,inferInstance,f,hf,hker,Γ.polycyclic⟩,?_⟩
  intro M _ _ _ φ hi
  obtain ⟨B,K,V,_,_,_,_,_,_,_,⟨D⟩⟩ := factor_of_embedding φ hi
  exact D.impossible step

end K55

