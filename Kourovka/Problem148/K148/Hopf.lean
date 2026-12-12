import Mathlib

namespace K148

open FreeGroup (of)

variable {ι : Type}

/-- On a finite set of vertices, complete each generator's partial left action
to a permutation. The free group acts by the resulting permutations. -/
private theorem extendSteps (s : Finset (FreeGroup ι)) :
    ∃ ρ : FreeGroup ι →* Equiv.Perm s, ∀ (a : ι) (p : s),
      of a * p.val ∈ s → (ρ (of a) p).val = of a * p.val := by
  have step (a : ι) : ∃ σ : Equiv.Perm s, ∀ p : s,
      of a * p.val ∈ s → (σ p).val = of a * p.val := by
    let D := {p : s // of a * p.val ∈ s}
    let tail : D → s := fun p => p.val
    let head : D → s := fun p => ⟨of a * p.val.val, p.property⟩
    have hinj : Function.Injective head := by
      intro p q hpq
      exact Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val hpq)))
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair tail head Subtype.val_injective hinj
    exact ⟨σ, fun p hp => congrArg Subtype.val (hσ ⟨p, hp⟩)⟩
  choose σ hσ using step
  refine ⟨FreeGroup.lift σ, ?_⟩
  intro a p hp
  rw [FreeGroup.lift_apply_of]
  exact hσ a p hp

/-- Each word acting on one vertex uses only finitely many intermediate
vertices. Any completion of the steps on a set containing them agrees there. -/
private theorem finitePath (x g : FreeGroup ι) :
    ∃ t : Finset (FreeGroup ι), ∀ (s : Finset (FreeGroup ι)), t ⊆ s →
      ∀ ρ : FreeGroup ι →* Equiv.Perm s,
        (∀ (a : ι) (p : s), of a * p.val ∈ s → (ρ (of a) p).val = of a * p.val) →
        ∀ p : s, p.val = g → (ρ x p).val = x * g := by
  classical
  induction x using FreeGroup.induction_on generalizing g with
  | one =>
    refine ⟨∅, ?_⟩
    intro s _ ρ _ p hp
    rw [map_one, Equiv.Perm.one_apply, one_mul, hp]
  | of a =>
    refine ⟨{of a * g}, ?_⟩
    intro s hs ρ hρ p hp
    subst g
    exact hρ a p (hs (Finset.mem_singleton_self _))
  | inv_of a _ =>
    refine ⟨{(of a)⁻¹ * g}, ?_⟩
    intro s hs ρ hρ p hp
    subst g
    let q : s := ⟨(of a)⁻¹ * p.val, hs (Finset.mem_singleton_self _)⟩
    have he : of a * q.val = p.val := mul_inv_cancel_left _ _
    have hq : ρ (of a) q = p :=
      Subtype.ext ((hρ a q (he.symm ▸ p.property)).trans he)
    have hinv : (ρ (of a))⁻¹ p = q := Equiv.Perm.inv_eq_iff_eq.mpr hq.symm
    rw [map_inv, hinv]
  | mul x y ix iy =>
    obtain ⟨tx, hx⟩ := ix (y * g)
    obtain ⟨ty, hy⟩ := iy g
    refine ⟨tx ∪ ty, ?_⟩
    intro s hs ρ hρ p hp
    obtain ⟨hsx, hsy⟩ := Finset.union_subset_iff.mp hs
    rw [map_mul, Equiv.Perm.mul_apply, mul_assoc]
    exact hx s hsx ρ hρ _ (hy s hsy ρ hρ p hp)

/-- Precomposition by a surjection is injective on homomorphisms. For finite
rank and finite target there are only finitely many, so it is surjective. -/
private theorem factorFinite [Finite ι] {H : Type} [Group H] [Finite H]
    (f : FreeGroup ι →* FreeGroup ι) (hf : Function.Surjective f)
    (ρ : FreeGroup ι →* H) : ∃ ψ : FreeGroup ι →* H, ψ.comp f = ρ := by
  let : Finite (FreeGroup ι →* H) := Finite.of_equiv (ι → H) FreeGroup.lift
  let pre : (FreeGroup ι →* H) → (FreeGroup ι →* H) := fun ψ => ψ.comp f
  have hpre : Function.Injective pre := by
    intro ψ χ h
    apply MonoidHom.ext
    intro g
    obtain ⟨x, rfl⟩ := hf g
    exact DFunLike.congr_fun h x
  exact Finite.surjective_of_injective hpre ρ

/-- A surjective endomorphism of the rank-two free group is injective. -/
theorem hopf (f : FreeGroup Bool →* FreeGroup Bool) (hf : Function.Surjective f) :
    Function.Injective f := by
  classical
  apply (injective_iff_map_eq_one f).mpr
  intro x hx
  obtain ⟨t, ht⟩ := finitePath x 1
  let s := insert (1 : FreeGroup Bool) t
  let p : s := ⟨1, Finset.mem_insert_self _ _⟩
  obtain ⟨ρ, hρ⟩ := extendSteps s
  have hp := ht s (Finset.subset_insert _ _) ρ hρ p rfl
  obtain ⟨ψ, hψ⟩ := factorFinite f hf ρ
  rw [← hψ, MonoidHom.comp_apply, hx, map_one, Equiv.Perm.one_apply, mul_one] at hp
  exact hp.symm

end K148
