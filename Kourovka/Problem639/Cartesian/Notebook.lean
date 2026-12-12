import Cartesian.Class
import Cartesian.Descent
import Cartesian.Diagonal
import Cartesian.Seed

set_option autoImplicit false
universe u
namespace Cartesian

theorem target_excluded {S : Type u} [Group S] [IsSimpleGroup S] (s : Seed S) :
    ¬ Built (target S) := by
  intro h
  obtain ⟨X⟩ := initial h
  obtain ⟨Z, ⟨L⟩⟩ := chain s X
  exact no_chain s Z L

/-- Kourovka 6.39, final question. The class contains all abelian groups,
including the infinite cyclic group, and omits the graph of the eventual-value
map on eventually constant sequences with values in the alternating group A5. -/
theorem kourovka_6_39_cartesian :
    ∃ C : Cls.{u}, Radical C ∧ Products C ∧
      (∀ (G : Type u) [Group G], Abelian G → C G) ∧
      (∃ (G : Type u) (_ : Group G), ¬ C G) := by
  obtain ⟨S, gS, simple, ⟨s⟩⟩ := seed_exists.{u}
  exact ⟨Built, radical_built, products_built, fun _ _ => abelian_built,
    target S, inferInstance, target_excluded s⟩

end Cartesian
