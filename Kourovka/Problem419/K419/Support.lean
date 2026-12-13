import K419.Defs
import Mathlib.Algebra.Group.Support
import Mathlib.Data.Set.Finite.Basic

namespace K419

abbrev Rows (Q : Type*) [Group Q] := {H : Subgroup Q // LS H}

/-- The restricted direct product of countably many copies of each locally
solvable subgroup, indexed by actual subgroups rather than isomorphism types. -/
def supportGroup (Q : Type*) [Group Q] : Subgroup (Rows Q × ℕ → Q) where
  carrier := {r | (∀ i, r i ∈ i.1.val) ∧ (Function.mulSupport r).Finite}
  one_mem' := by
    refine ⟨fun i => i.1.val.one_mem, Set.finite_empty.subset ?_⟩
    intro i hi
    exact (hi rfl).elim
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun i => i.1.val.mul_mem (ha.1 i) (hb.1 i), (ha.2.union hb.2).subset ?_⟩
    intro i hi
    by_contra h
    simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at h
    exact hi (by change a i * b i = 1; rw [h.1, h.2, one_mul])
  inv_mem' := by
    intro a ha
    refine ⟨fun i => i.1.val.inv_mem (ha.1 i), ha.2.subset ?_⟩
    intro i hi h
    exact hi (by change (a i)⁻¹ = 1; rw [h, inv_one])

end K419
