import K937.Matrix
import K937.Chain
import K937.Affine
import K937.Tower
import K937.Action

namespace K937

/-- Kourovka 9.37 (Mukhin), in stronger form. Every topologically finitely
generated closed subgroup is soluble. Even the family of all abstract maps
to soluble groups fails to separate points of the ambient group. -/
theorem kourovka_9_37.{v} :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ LocallyCompactSpace G ∧ T2Space G ∧
      (∃ s : Set G, IsCompact s ∧ Subgroup.closure s = ⊤) ∧
      (∀ H : Subgroup G, IsClosed (H : Set G) →
        (∃ s : Finset G, closure (Subgroup.closure (s : Set G) : Set G) = (H : Set G)) →
        Group.IsSolvable H) ∧
      (∃ x : G, x ≠ 1 ∧
        ∀ (Q : Type v) [Group Q] [Group.IsSolvable Q] (f : G →* Q), f x = 1) := by
  obtain ⟨A,g,fin,hp,hfinite,hns⟩ := matrixFamily
  letI : ∀ n, TopologicalSpace (A n) := fun _ => ⊥
  letI : ∀ n, DiscreteTopology (A n) := fun _ => ⟨rfl⟩
  obtain ⟨c⟩ := chain_exists A hp
  obtain ⟨T⟩ := buildTower c
  letI := (Ultra.limit T.D).nf
  letI : ProperSpace (Ultra.limit T.D).K :=
    (Ultra.limit T.D).proper (Ultra.diagonal T.D)
  refine affine.{v} hfinite ?_ hns T.action T.faithful T.cont
  intro S hs
  letI : Finite S := hs.to_subtype
  exact finite_subgroup_solvable A hp S

end K937
