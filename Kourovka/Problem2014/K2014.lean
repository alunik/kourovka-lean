import K2014.Binary
import K2014.Ternary
import K2014.Free
import K2014.Models

namespace K2014

/-- Bergman's Kourovka 20.14, both parts. The same group is used to define
the variety and to realize the binary coproduct as a subgroup. -/
theorem bergman : ∃ (G : Type) (_ : Group G), Fits G Bool ∧ ¬ Fits G (Fin 3) := by
  obtain ⟨F,inst,s,u,r⟩ := raw_exists
  let N := Subgroup.normalClosure (Set.range (rel s u))
  let q := QuotientGroup.mk' N
  have onto : Function.Surjective q := QuotientGroup.mk'_surjective N
  have ker : ∀ x, q x = 1 ↔ x ∈ N := fun x => QuotientGroup.eq_one_iff x
  exact ⟨F ⧸ N,inferInstance,binary tests r q onto ker,
    no_three tests (present_quot r q onto ker)⟩

end K2014
