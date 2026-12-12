import Bergman.Action

/-!
Each row only queries the substitutions at earlier rows or on the fixed
identity column and reserve. We first solve the recursion for the values
at the words h_n(a_i), then obtain the desired intertwining map E.
-/
set_option autoImplicit false
noncomputable section

namespace Bergman
open Tolstykh
open FreeGroup (of)
universe u
variable {X : Type u} (e : Board X ≃ X)

private def substRow (t : X → ℕ → FreeGroup X) : FreeGroup X →* FreeGroup X :=
  FreeGroup.lift fun x =>
    match e.symm x with
    | .inr b => rest e b
    | .inl (i,g) => S e g (match colour g with
      | none => cell e i 1
      | some n => t i n)

private theorem subst_cell (t : X → ℕ → FreeGroup X) (i : X) (g : Γ) :
    substRow e t (cell e i g) = S e g (match colour g with
      | none => cell e i 1
      | some n => t i n) := by
  simp only [cell, substRow, FreeGroup.lift_apply_of, e.symm_apply_apply]

private theorem subst_one (t : X → ℕ → FreeGroup X) (i : X) :
    substRow e t (cell e i 1) = cell e i 1 := by
  simp [subst_cell, colour_one]

private theorem subst_rest (t : X → ℕ → FreeGroup X) (x : X) :
    substRow e t (rest e x) = rest e x := by
  simp only [rest, substRow, FreeGroup.lift_apply_of, e.symm_apply_apply]

variable (h : ℕ → AutF X) {r : X → X → Prop}

private theorem solveRows (wf : WellFounded r) (hr : ∀ n, Ready e r (h n)) :
    ∃ t : X → ℕ → FreeGroup X, ∀ i n, t i n = substRow e t (h n (cell e i 1)) := by
  classical
  let F (i : X) (prev : ∀ j, r j i → ℕ → FreeGroup X) (n : ℕ) :=
    substRow e (fun j => if hj : r j i then prev j hj else fun _ => 1) (h n (cell e i 1))
  let t : X → ℕ → FreeGroup X := wf.fix F
  refine ⟨t, ?_⟩
  intro i n
  have reci : t i = F i (fun j _ => t j) := wf.fix_eq F i
  rw [reci]
  apply (hr n).prior i
  · intro j k hj
    rcases hj with rfl | hj
    · rw [subst_one, subst_one]
    · rw [subst_cell, subst_cell, dite_eq_left hj]
  · intro x
    rw [subst_rest, subst_rest]

/-- E(D(w)) will be w. Its equivariance follows from the single exceptional
edge entering the identity column in each positive direction. -/
theorem inverse_map (wf : WellFounded r) (hr : ∀ n, Ready e r (h n)) :
    ∃ E : FreeGroup X →* FreeGroup X,
      (∀ i, E (cell e i 1) = cell e i 1) ∧ (∀ b, E (rest e b) = rest e b) ∧
      ∀ n w, E (Q e h (of n) w) = S e (of n) (E w) := by
  obtain ⟨t, ht⟩ := solveRows e h wf hr
  refine ⟨substRow e t, subst_one e t, subst_rest e t, ?_⟩
  intro n w
  apply foot_eq w ((substRow e t).comp (Q e h (of n)).toMonoidHom)
    ((S e (of n)).toMonoidHom.comp (substRow e t))
  intro x _
  change substRow e t (Q e h (of n) (of x)) = S e (of n) (substRow e t (of x))
  rw [Q_of, MulAut.mul_apply]
  obtain ⟨⟨i,k⟩ | b, rfl⟩ := e.surjective x
  · rw [S_step]
    by_cases hk : of n * k = 1
    · rw [hk, subst_cell e t i k, colour_back _ _ hk, ← MulAut.mul_apply,
        ← map_mul, hk, map_one, MulAut.one_apply]
      exact (ht i n).symm
    · rw [(hr n).fixed i _ hk, subst_cell, subst_cell, colour_step _ _ hk, map_mul,
        MulAut.mul_apply]
  · rw [S_rest, (hr n).spare, subst_rest, S_rest]

end Bergman
