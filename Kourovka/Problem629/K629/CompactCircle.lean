import Mathlib

set_option autoImplicit false
noncomputable section
namespace K629

/-- The group of continuous automorphisms, with composition as multiplication. -/
instance topAutGroup (G : Type*) [Group G] [TopologicalSpace G] :
    Group (G ≃ₜ* G) where
  mul a b := b.trans a
  one := ContinuousMulEquiv.refl G
  inv a := a.symm
  mul_assoc _ _ _ := ContinuousMulEquiv.ext fun _ => rfl
  one_mul _ := ContinuousMulEquiv.ext fun _ => rfl
  mul_one _ := ContinuousMulEquiv.ext fun _ => rfl
  inv_mul_cancel a := ContinuousMulEquiv.ext a.symm_apply_apply

namespace CompactModel
abbrev T := AddCircle (1 : ℝ)
/-- Lift a continuous circle homomorphism to an additive map on ℝ. -/
theorem circle_int (f : T →+ T) (hf : Continuous f) :
    ∃ n : ℤ, ∀ x : ℝ, f (x : T) = ((x * (n : ℝ) : ℝ) : T) := by
  let p : ℝ → T := fun x => x
  have hp : IsCoveringMap p := AddCircle.isCoveringMap_coe (1 : ℝ)
  let g : C(ℝ,T) := ⟨f ∘ p, hf.comp hp.continuous⟩
  obtain ⟨h, ⟨h0, hh⟩, _⟩ := hp.existsUnique_continuousMap_lifts g 0 0
    (show (0 : T) = f 0 from (map_zero f).symm)
  have lift (x : ℝ) : (h x : T) = f (x : T) := congrFun hh x
  have hadd (x y : ℝ) : h (x+y) = h x + h y := by
    have hxy : (fun z : ℝ => h (z+y)) = (fun z => h z + h y) := by
      apply hp.eq_of_comp_eq (h.continuous.comp (continuous_id.add continuous_const))
        (h.continuous.add continuous_const) _ 0
      · simp [h0]
      · funext z
        change (h (z+y) : T) = ((h z + h y : ℝ) : T)
        rw [lift, AddCircle.coe_add, AddCircle.coe_add, lift, lift, map_add]
    exact congrFun hxy x
  let l : ℝ →L[ℝ] ℝ := (AddMonoidHom.mk' h hadd).toRealLinearMap h.continuous
  have h1 : (h 1 : T) = 0 := by rw [lift, AddCircle.coe_period, map_zero]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h1
  rw [zsmul_eq_mul, mul_one] at hn
  refine ⟨n, fun x => ?_⟩
  have hx : h x = x * (n : ℝ) := by
    rw [hn]
    change l x = x * l 1
    simpa only [smul_eq_mul, mul_one] using l.map_smul x (1 : ℝ)
  rw [← lift, hx]

theorem circle_sign (f g : T →+ T) (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) :
    (∀ x, f x = x) ∨ (∀ x, f x = -x) := by
  obtain ⟨n, hn⟩ := circle_int f hf
  obtain ⟨m, hm⟩ := circle_int g hg
  have hp := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hl : (fun x : ℝ => x * (n : ℝ) * m) = id := by
    apply hp.eq_of_comp_eq (by fun_prop) continuous_id _ 0
    · simp
    · funext x
      change ((x * (n : ℝ) * m : ℝ) : T) = (x : T)
      rw [← hm, ← hn, hgf]
  have hnm : n * m = 1 := by
    have h := congrFun hl 1
    simp only [id_eq, one_mul] at h
    exact_mod_cast h
  have hu : IsUnit n := ⟨⟨n, m, hnm, (mul_comm _ _).trans hnm⟩, rfl⟩
  rcases Int.isUnit_iff.mp hu with rfl | rfl
  · left; intro x
    induction x using QuotientAddGroup.induction_on with
    | _ t => simpa using hn t
  · right; intro x
    induction x using QuotientAddGroup.induction_on with
    | _ t => simpa [AddCircle.coe_neg] using hn t

theorem circle_torsion {t : T} (ht : (7 : ℕ) • t = 0) :
    ∃ a : ZMod 7, ZMod.toAddCircle a = t := by
  obtain ⟨m, _, hm⟩ := (AddCircle.nsmul_eq_zero_iff (by decide : 0 < 7)).mp ht
  exact ⟨m, by simpa only [ZMod.toAddCircle_natCast, mul_one] using hm⟩

end CompactModel
end K629
