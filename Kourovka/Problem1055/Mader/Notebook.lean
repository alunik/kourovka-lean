import Mader.Chain
import Mader.Socle
import Mader.Split

set_option autoImplicit false
universe u
namespace Mader

/-- Kourovka Notebook 10.55 (Mader, communicated by Rychkov).
The three conditions use only invariant subgroups of A[p] and the separately
induced actions on A[p] and A/pA. See Tests.lean for the two matrix conditions. -/
theorem kourovka_10_55 {A : Type u} [AddCommGroup A] {p : ℕ}
    (hp : p.Prime) (ha : Primary p A) :
    EndoSlender A ↔ ¬ CompleteChain p A ∧ SocleTest p A ∧ TopTest p A := by
  constructor
  · intro hs
    refine ⟨no_chain hs, ?_, ?_⟩
    · exact matrix_of_slender hs _ _ (fun _ _ => rfl)
    · exact matrix_of_slender hs _ _ (fun _ => ⟨0, by simp⟩)
  · rintro ⟨hc, s, t⟩
    apply socle_slender hp ha
    by_contra hf
    exact exclude_common hp s t (common_of_failure hf hc)

end Mader
