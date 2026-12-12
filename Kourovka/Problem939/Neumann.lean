import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Ordinal.Basic
import Neumann.Markers
import Neumann.Count
import Neumann.Match

/-! # Kourovka Notebook 9.39 (P. M. Neumann)

Choose a well-order of the prescribed cardinality. Compare tests separately at
each index modulo a single ultrafilter. The two final segments and finite-size
labels control the number of orbits from above, and a strict jump at every
index gives the reverse bound.
-/

namespace Neumann

open Cardinal Filter
open scoped Pointwise

/-- Every infinite cardinal at most the continuum occurs as the exact number
of orbits on **all** subsets of any countably infinite set. -/
theorem kourovka_9_39 (Ω : Type) [Countable Ω] [Infinite Ω] (m : Cardinal.{0})
    (hm : ℵ₀ ≤ m) (hc : m ≤ 𝔠) :
    ∃ G : Subgroup (Equiv.Perm Ω), Cardinal.mk (Quotient (MulAction.orbitRel G (Set Ω))) = m := by
  let α := m.ord.ToType
  have hα : #α = m := Cardinal.mk_ord_toType m
  let : Infinite α := Cardinal.aleph0_le_mk_iff.mp (hm.trans_eq hα.symm)
  obtain ⟨e⟩ : Nonempty ((ℕ × ℕ) ≃ Ω) :=
    Cardinal.eq.mp ((Cardinal.mk_eq_aleph0 (ℕ × ℕ)).trans (Cardinal.mk_eq_aleph0 Ω).symm)
  obtain ⟨U, f, b, hu, hb, hf⟩ := markers α (hα.trans_le hc)
  refine ⟨stabilizers e U f, Eq.trans ?_ hα⟩
  apply orbit_count (stabilizers e U f) (fun a => test e U (f a)) (negligible e U)
  · intro a c hac X hX
    exact test_mono e U ((hf a c hac).mono fun _ h => h.le) hX
  · exact separate e U f hf
  · exact fun g hg => ((mem_stabilizers e U f g).mp hg).2
  · exact match_sets e U f hu b hb

end Neumann
