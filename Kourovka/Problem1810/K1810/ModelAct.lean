import K1810.Model
import K1810.LayerDefs
import K1810.Act

set_option autoImplicit false
namespace K1810
open SemidirectProduct

variable {T Λ E P : Type} [Group T] [Group P] [MulAction P Λ] [MulAction P E]

private theorem act_axis_le {ι : Type} (a : P → ι → ι)
    (ha : ∀ i, a 1 i = i) (hm : ∀ p q i, a (p * q) i = a p (a q i))
    (g : (ι → T) ⋊[powerAct T a ha hm] P) (i : ι) :
    act g ((factor T i).map inl) ≤ (factor T (a g.right i)).map inl := by
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  refine ⟨g.left * powerAct T a ha hm g.right f * g.left⁻¹, ?_, ?_⟩
  · intro j hj
    have hj' : a g.right⁻¹ j ≠ i := by
      intro h
      apply hj
      rw [← h, ← hm, mul_inv_cancel, ha]
    change g.left j * f (a g.right⁻¹ j) * (g.left j)⁻¹ = 1
    rw [hf _ hj', mul_one, mul_inv_cancel]
  · apply SemidirectProduct.ext <;> simp

private theorem act_axis_power {ι : Type} (a : P → ι → ι)
    (ha : ∀ i, a 1 i = i) (hm : ∀ p q i, a (p * q) i = a p (a q i))
    (g : (ι → T) ⋊[powerAct T a ha hm] P) (i : ι) :
    act g ((factor T i).map inl) = (factor T (a g.right i)).map inl := by
  refine le_antisymm (act_axis_le a ha hm g i) ?_
  have h := act_axis_le a ha hm g⁻¹ (a g.right i)
  rw [inv_right, ← hm, inv_mul_cancel, ha] at h
  have h' := Subgroup.map_mono (f := (MulAut.conj g).toMonoidHom) h
  change act g (act g⁻¹ _) ≤ act g _ at h'
  rwa [← act_mul, mul_inv_cancel, act_one] at h'

theorem act_axis_mid (u : Mid T Λ P) (i : Λ) :
    act u ((factor T i).map inl) = (factor T (u.right • i)).map inl :=
  act_axis_power (fun (p : P) (i : Λ) => p • i) (one_smul P) mul_smul u i

theorem act_axis_low {C : Graph Λ E P} (g : W T C) (z : E × T) :
    act g ((factor T z).map inl) = (factor T (actZ C g.right z)).map inl :=
  act_axis_power (actZ C) (actZ_one C) (actZ_mul C) g z

end K1810
