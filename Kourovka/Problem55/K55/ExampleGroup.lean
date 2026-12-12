import K55.ExampleModule
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.Pi.Torsion
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.GroupTheory.Finiteness

/-! Restricting the induced representation to the orbit subgroup and forming the example. -/

noncomputable section

namespace K55
open Multiplicative (ofAdd toAdd)

namespace Model

def δ (g : Γ) : Space ≃+ Space := AddEquiv.toMultiplicative.symm (ρ g)

lemma δ_one (f : Space) : δ 1 f = f := by
  change (ρ 1 (ofAdd f)).toAdd = f
  rw [map_one, MulAut.one_apply, toAdd_ofAdd]

lemma δ_mul (g h : Γ) (f : Space) : δ (g*h) f = δ g (δ h f) := by
  change (ρ (g*h) (ofAdd f)).toAdd = _
  rw [map_mul, MulAut.mul_apply]
  rfl

def orbit : AddSubgroup Space := AddSubgroup.closure (Set.range fun g => δ g base.toAdd)

lemma δ_mem (g : Γ) {f : Space} (hf : f ∈ orbit) : δ g f ∈ orbit := by
  have hl : orbit ≤ orbit.comap (δ g).toAddMonoidHom := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨h, rfl⟩
    change δ g (δ h base.toAdd) ∈ orbit
    exact AddSubgroup.subset_closure ⟨g*h, δ_mul g h _⟩
  exact hl hf

end Model

abbrev A := ↥Model.orbit

theorem A.torsionFree : IsAddTorsionFree A := inferInstance

def act (g : Γ) (a : A) : A := ⟨Model.δ g a.val, Model.δ_mem g a.property⟩

@[simp] lemma act_one (a : A) : act 1 a = a := Subtype.ext (Model.δ_one _)
lemma act_mul (g h : Γ) (a : A) : act (g*h) a = act g (act h a) :=
  Subtype.ext (Model.δ_mul _ _ _)

@[simp] lemma act_zero (g : Γ) : act g 0 = 0 := Subtype.ext (map_zero (Model.δ g))
lemma act_add (g : Γ) (a b : A) : act g (a+b) = act g a + act g b :=
  Subtype.ext (map_add (Model.δ g) a.val b.val)

def action : Γ →* MulAut (Multiplicative A) where
  toFun g := {
    toFun := fun a => ofAdd (act g a.toAdd)
    invFun := fun a => ofAdd (act g⁻¹ a.toAdd)
    left_inv := by
      intro a
      change ofAdd (act g⁻¹ (act g a.toAdd)) = a
      rw [← act_mul, inv_mul_cancel, act_one, ofAdd_toAdd]
    right_inv := by
      intro a
      change ofAdd (act g (act g⁻¹ a.toAdd)) = a
      rw [← act_mul, mul_inv_cancel, act_one, ofAdd_toAdd]
    map_mul' := fun a b => congrArg ofAdd (act_add g a.toAdd b.toAdd) }
  map_one' := MulEquiv.ext fun a => congrArg ofAdd (act_one a.toAdd)
  map_mul' g h := MulEquiv.ext fun a => congrArg ofAdd (act_mul g h a.toAdd)

lemma action_apply (g : Γ) (a : A) : action g (ofAdd a) = ofAdd (act g a) := rfl

lemma act_injective (g : Γ) : Function.Injective (act g) := by
  intro a b e
  have h := congrArg (act g⁻¹) e
  simpa only [← act_mul, inv_mul_cancel, act_one] using h

theorem z_double (a : A) : act Γ.Z a = a + a := by
  apply Subtype.ext
  exact congrArg toAdd (Model.ρ_Z (ofAdd a.val))

theorem double_surjective : Function.Surjective (fun a : A => a + a) := by
  intro a
  refine ⟨act Γ.Z⁻¹ a, ?_⟩
  change act Γ.Z⁻¹ a + act Γ.Z⁻¹ a = a
  rw [← z_double, ← act_mul, mul_inv_cancel, act_one]

def v₀ : A := ⟨Model.base.toAdd, AddSubgroup.subset_closure ⟨1, Model.δ_one _⟩⟩

lemma v₀_ne_zero : v₀ ≠ 0 := by
  intro h
  apply Model.base_ne_one
  exact Multiplicative.ext (congrArg Subtype.val h)

lemma v₀_rel : v₀ = act Γ.X v₀ + act Γ.Y v₀ := by
  apply Subtype.ext
  exact congrArg toAdd Model.base_rel

def v (n : ℕ) : A := act (Γ.T^n) v₀

lemma v_ne_zero (n : ℕ) : v n ≠ 0 := by
  intro e
  apply v₀_ne_zero
  apply act_injective (Γ.T^n)
  rw [act_zero]
  exact e

lemma v_rel (n : ℕ) : v n =
    act (Γ.ι ((H.τ^n) H.X)) (v n) + act (Γ.ι ((H.τ^n) H.Y)) (v n) := by
  have h := congrArg (act (Γ.T^n)) v₀_rel
  rw [act_add, ← act_mul, ← act_mul] at h
  rw [Γ.ι_tau_pow, Γ.ι_tau_pow, v, ← act_mul _ _ v₀, ← act_mul _ _ v₀,
    inv_mul_cancel_right, inv_mul_cancel_right]
  exact h

theorem orbit_induction {P : A → Prop} (a : A)
    (hOrbit : ∀ g, P (act g v₀)) (h0 : P 0)
    (hAdd : ∀ x y, P x → P y → P (x+y)) (hNeg : ∀ x, P x → P (-x)) : P a := by
  refine AddSubgroup.closure_induction (p := fun x hx => P ⟨x,hx⟩) ?_ h0 ?_ ?_ a.property
  · rintro _ ⟨g,rfl⟩
    exact hOrbit g
  · intro x y hx hy hp hq
    exact hAdd ⟨x,hx⟩ ⟨y,hy⟩ hp hq
  · intro x hx hp
    exact hNeg ⟨x,hx⟩ hp

abbrev G := Multiplicative A ⋊[action] Γ

namespace G

open SemidirectProduct

theorem generates :
    Subgroup.closure ({inl (ofAdd v₀), inr Γ.X, inr Γ.T} : Set G) = ⊤ := by
  let S := Subgroup.closure ({inl (ofAdd v₀), inr Γ.X, inr Γ.T} : Set G)
  have hv : inl (ofAdd v₀) ∈ S := Subgroup.subset_closure (by simp)
  have hx : inr Γ.X ∈ S := Subgroup.subset_closure (by simp)
  have ht : inr Γ.T ∈ S := Subgroup.subset_closure (by simp)
  have hir (g : Γ) : inr g ∈ S := Γ.induction_for_subgroup (S.comap inr) hx ht g
  have hil (a : A) : inl (ofAdd a) ∈ S := by
    refine orbit_induction (P := fun x => inl (ofAdd x) ∈ S) a ?_ ?_ ?_ ?_
    · intro g
      rw [← action_apply, inl_aut]
      exact S.mul_mem (S.mul_mem (hir g) hv) (hir g⁻¹)
    · rw [ofAdd_zero, map_one]
      exact S.one_mem
    · intro x y px py
      rw [ofAdd_add, map_mul]
      exact S.mul_mem px py
    · intro x px
      rw [ofAdd_neg, map_inv]
      exact S.inv_mem px
  apply top_unique
  intro x _
  rw [← inl_left_mul_inr_right x]
  exact S.mul_mem (hil x.left.toAdd) (hir x.right)

theorem fg : Group.FG G := Group.fg_iff.mpr ⟨_, generates, by simp⟩

theorem abelianByPolycyclic :
    ∃ (f : G →* Γ), Function.Surjective f ∧ IsMulCommutative f.ker := by
  refine ⟨rightHom, rightHom_surjective, IsMulCommutative.of_comm ?_⟩
  intro x y
  have hx : x.val.right = 1 := x.property
  have hy : y.val.right = 1 := y.property
  apply Subtype.ext
  change x.val * y.val = y.val * x.val
  apply SemidirectProduct.ext <;> simp [hx, hy, mul_comm]

end G
end K55
