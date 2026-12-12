import Mader.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Group.Prod

set_option autoImplicit false
universe u
namespace Mader

variable {A : Type u} [AddCommGroup A] {p : ℕ}

/-- A surjection splits if its kernel is killed by p and embeds in M/pM.
The condition on p-multiples expresses both properties at once. -/
private theorem split_p_kernel {M : Type u} [AddCommGroup M]
    (hp : p.Prime) (π : M →+ A) (hπ : Function.Surjective π)
    (h : ∀ x, p • π x = 0 → p • x = 0) :
    ∃ σ : A →+ M, Function.RightInverse σ π := by
  let : Fact p.Prime := ⟨hp⟩
  let P : AddSubgroup M := (p • AddMonoidHom.id M).range
  have hpP : ∀ x : M, p • x ∈ P := fun x => ⟨x, rfl⟩
  have hpK : ∀ x : π.ker, p • x = 0 := by
    intro x
    apply Subtype.ext
    exact h x.val (by rw [show π x.val = 0 from x.property, smul_zero])
  let : Module (ZMod p) (M ⧸ P) := QuotientAddGroup.zmodModule hpP
  let : Module (ZMod p) π.ker := AddCommGroup.zmodModule hpK
  let q := QuotientAddGroup.mk' P
  let i : π.ker →ₗ[ZMod p] (M ⧸ P) := (q.comp π.ker.subtype).toZModLinearMap p
  have hi : ∀ x : π.ker, i.toAddMonoidHom x = 0 → x = 0 := by
    intro x hx
    change (QuotientAddGroup.mk x.val : M ⧸ P) = 0 at hx
    obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff x.val).mp hx
    change p • y = x.val at hy
    have hy' : p • π y = 0 := by
      rw [← map_nsmul, hy]
      exact x.property
    apply Subtype.ext
    exact hy.symm.trans (h y hy')
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.mpr hi)
  -- Subtract the kernel component before descending through π.
  let t : M →+ M := AddMonoidHom.id M - π.ker.subtype.comp (r.toAddMonoidHom.comp q)
  have ht : π.ker ≤ t.ker := by
    intro x hx
    let k : π.ker := ⟨x, hx⟩
    have hfix : r.toAddMonoidHom (q x) = k := LinearMap.congr_fun hr k
    change x - (r.toAddMonoidHom (q x)).val = 0
    rw [hfix]
    exact sub_self x
  let σ : A →+ M := π.liftOfSurjective hπ ⟨t, ht⟩
  refine ⟨σ, ?_⟩
  intro a
  obtain ⟨x, rfl⟩ := hπ a
  have hσ : σ (π x) = t x :=
    π.liftOfRightInverse_comp_apply (Function.surjInv hπ)
      (Function.rightInverse_surjInv hπ) ⟨t, ht⟩ x
  rw [hσ]
  change π (x - (r.toAddMonoidHom (q x)).val) = π x
  rw [map_sub, show π (r.toAddMonoidHom (q x)).val = 0 from (r.toAddMonoidHom (q x)).property, sub_zero]

/-- An endomorphism that is zero on A[p] and on A/pA is divisible by p. -/
theorem layer_divisible (hp : p.Prime) (f : Op A) (hf : LayerZero p f) :
    ∃ g : Op A, f = p • g := by
  let M : AddSubgroup (A × A) :=
    { carrier := {x | f x.1 = p • x.2}
      zero_mem' := by
        change f 0 = p • (0 : A)
        rw [map_zero, smul_zero]
      add_mem' := by
        intro x y hx hy
        change f x.1 = p • x.2 at hx
        change f y.1 = p • y.2 at hy
        change f (x.1 + y.1) = p • (x.2 + y.2)
        rw [map_add, smul_add, hx, hy]
      neg_mem' := by
        intro x hx
        change f x.1 = p • x.2 at hx
        change f (-x.1) = p • (-x.2)
        rw [map_neg, smul_neg, hx] }
  let π : M →+ A := (AddMonoidHom.fst A A).comp M.subtype
  have hπ : Function.Surjective π := by
    intro a
    obtain ⟨b, hb⟩ := hf.2 a
    exact ⟨⟨(a, b), hb⟩, rfl⟩
  have h : ∀ x : M, p • π x = 0 → p • x = 0 := by
    intro x hx
    apply Subtype.ext
    apply Prod.ext
    · exact hx
    · exact (show f x.val.1 = p • x.val.2 from x.property).symm.trans (hf.1 _ hx)
  obtain ⟨σ, hσ⟩ := split_p_kernel hp π hπ h
  refine ⟨(AddMonoidHom.snd A A).comp (M.subtype.comp σ), ?_⟩
  apply AddMonoidHom.ext
  intro a
  change f a = p • (σ a).val.2
  exact (congrArg f (hσ a)).symm.trans (σ a).property

end Mader
