import Bergman.Generate
import Bergman.Levels
import Bergman.Paths
import Bergman.Tree

/-! A negative answer to G. M. Bergman's Question 9.2, Kourovka 17.23. -/

set_option autoImplicit false

namespace Bergman

open Set Equiv Function

-- Select the direct projection used in the independent specification. The wider
-- imports also provide a path through ConditionallyCompleteLattice.
attribute [local instance 2000] CompleteLattice.toLattice

/-- Even a countable set of extra permutations does not suffice for either subgroup. -/
theorem kourovka_17_23 {X : Type} [Countable X] [Infinite X] :
    ∃ G H : Subgroup (Equiv.Perm X), G ⊔ H = ⊤ ∧
      ∀ F : Set (Equiv.Perm X), F.Countable →
        G ⊔ Subgroup.closure F ≠ ⊤ ∧ H ⊔ Subgroup.closure F ≠ ⊤ := by
  obtain ⟨e⟩ := tree_equiv X
  obtain ⟨code,hcode⟩ := code_exists X
  let A := branch e zeroLabel
  obtain ⟨L,hL,gen⟩ := generate A (branch_infinite e zeroLabel) (complement_infinite e)
  -- One generator for each permutation supported on the zero path.
  let I := {p : Perm X // ∀ x, x ∉ A → p x = x}
  let u (i : I) := relabel e (code i.val)
  let B (i : I) := branch e (code i.val)
  let g (i : I) := u i * i.val * (u i)⁻¹
  let G := Subgroup.closure (range g)
  let H := levels e ⊔ Subgroup.closure L
  refine ⟨G,H,gen (G ⊔ H) ?_ ?_, ?_⟩
  · intro p hp
    exact Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.subset_closure hp))
  · intro p hp
    let i : I := ⟨p,hp⟩
    have hg : g i ∈ G ⊔ H := Subgroup.mem_sup_left (Subgroup.subset_closure (mem_range_self i))
    have hu : u i ∈ G ⊔ H := Subgroup.mem_sup_right
      (Subgroup.mem_sup_left (relabel_mem e (code i.val)))
    have h := (G ⊔ H).mul_mem ((G ⊔ H).mul_mem ((G ⊔ H).inv_mem hu) hg) hu
    simp only [g, ← mul_assoc, inv_mul_cancel, one_mul] at h
    rw [mul_assoc, inv_mul_cancel, mul_one] at h
    exact h
  intro F hF
  constructor
  · have had : ∀ i j : I, i ≠ j → (B i ∩ B j).Finite :=
      fun i j h => branch_inter e _ _ (fun he => h (Subtype.ext (hcode he)))
    have hs : ∀ i x, x ∉ B i → g i x = x := by
      intro i x hx
      have hn : (u i).symm x ∉ A := by
        rintro ⟨n,hn⟩
        apply hx
        refine ⟨n, ?_⟩
        rw [← relabel_point, hn]
        exact (u i).apply_symm_apply x
      change u i (i.val ((u i).symm x)) = x
      rw [i.property _ hn, (u i).apply_symm_apply]
    unfold G
    rw [← Subgroup.closure_union]
    exact paths_proper B g had hs (baseFilter e) (base_free e) (base_orbit e) F hF
  · have hh := levels_proper (levels e) (levels_finite e) (L ∪ F) (hL.countable.union hF)
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_union, ← sup_assoc] at hh
    exact hh

end Bergman
