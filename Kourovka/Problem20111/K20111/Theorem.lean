import K20111.Index
import K20111.Average
import K20111.Lifting
import K20111.Action
import K20111.Nonlinear

/-! Vannacci's Problem 20.111. Every normal subgroup in the argument is abstract. -/
namespace K20111

theorem openNormals : OpenNormals := by
  intro N m hm hn hne
  exact lift_tail hm hn (pure hm hn (scalable hm hn) hne)

theorem kourovka_20_111.{u} : Question.{u} :=
  ⟨G, inferInstance, residuallyFinite, hereditary openNormals,
    tree openNormals.all, nonlinear⟩

end K20111
