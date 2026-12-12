import Protasov.Basic

namespace Protasov

/-- Extend the representatives of the occupied colors to four distinct points.
Each selected point represents itself, and all other points keep a representative
of their original color. -/
theorem refine_colors (c : G → Color) :
    ∃ d : G → Color, Function.Surjective d ∧ ∀ x y, d x = d y → c x = c y := by
  classical
  let _ : Infinite G := Infinite.of_injective (FreeGroup.of : ℕ → G) FreeGroup.of_injective
  let reps := (Finset.univ : Finset Color).image (Function.invFun c)
  have hsize : reps.card ≤ 4 := Finset.card_image_le.trans (by simp [Color])
  obtain ⟨S, hS, hcard⟩ := Infinite.exists_superset_card_eq reps 4 hsize
  let e : ↥S ≃ Color := Finset.equivFinOfCardEq hcard
  let r : G → ↥S := fun x =>
    if hx : x ∈ S then ⟨x, hx⟩
    else ⟨Function.invFun c (c x), hS (Finset.mem_image_of_mem _ (Finset.mem_univ (c x)))⟩
  have fixed (x : ↥S) : r x.val = x := by simp [r, x.property]
  have preserved (x : G) : c (r x).val = c x := by
    by_cases hx : x ∈ S
    · simp [r, hx]
    · simp only [r, dite_eq_right hx]
      exact Function.invFun_eq ⟨x, rfl⟩
  refine ⟨fun x => e (r x), ?_, ?_⟩
  · intro i
    exact ⟨(e.symm i).val, (congrArg e (fixed (e.symm i))).trans (e.apply_symm_apply i)⟩
  · intro x y h
    rw [← preserved x, ← preserved y, e.injective h]

end Protasov
