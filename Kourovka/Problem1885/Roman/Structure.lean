import Roman.StructureCore
import Roman.Periodic

/-! The Noetherian case and the two conjugation words used to capture commutators. -/

namespace Roman
open GroupStep

universe u
variable {G : Type u} [Group G] [Group.IsSolvable G]

private theorem indexCriterion : PI.{u} := by
  intro H _ _ _ V h
  exact periodic_index V h

/-- A Noetherian subgroup of a soluble group with the orbit property is virtually abelian. -/
theorem va_of_noeth (o : OrbitLaw G) (P : Subgroup G) (hn : Noeth P) : VA P :=
  va_aux indexCriterion o P hn

/-- The two words induce identical conjugations on the chosen normal subgroup. -/
theorem action_step (o : OrbitLaw G) (P : Subgroup G) [P.Normal] (hn : Noeth P)
    (u b : G) : ∃ n : ℕ, 0 < n ∧ ∀ x ∈ P,
      let l := b * u^n * b⁻¹ * u^(2*n) * b * (u^(3*n))⁻¹
      let j := u^(2*n) * b * (u^(2*n))⁻¹
      l * x * l⁻¹ = j * x * j⁻¹ := by
  have : Group.FG P := hn P le_rfl
  obtain ⟨D,hd,hi,ha⟩ := characteristic_va indexCriterion (va_of_noeth o P hn)
  obtain ⟨n,hn',ht⟩ := fixes_pow o P hn D ha u
  exact ⟨n, hn', fun _ hx => marker_identity (ab_map ha) ht hx⟩

end Roman
