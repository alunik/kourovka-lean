import Bergman.Inverse

/-! Simultaneous conjugacy of the shifts to their prescribed twists. -/
set_option autoImplicit false
noncomputable section
namespace Bergman

open Tolstykh
open FreeGroup (of freeGroupCongr)
universe u
variable {X : Type u} (e : Board X ≃ X) (h : ℕ → AutF X)
    (E : FreeGroup X →* FreeGroup X) (e0 : ∀ i, E (cell e i 1) = cell e i 1)
    (eb : ∀ b, E (rest e b) = rest e b)
    (eq : ∀ n w, E (Q e h (of n) w) = S e (of n) (E w))

include e0 eb eq in
private theorem ED : Function.LeftInverse E (D e h) := by
  have equiv (w : FreeGroup X) : ∀ g, E (Q e h g w) = S e g (E w) := by
    apply walk
    · simp
    · intro n g ih
      rw [map_mul, map_mul, MulAut.mul_apply, eq, ih, MulAut.mul_apply]
    · intro n g ih
      apply (S e (of n)).injective
      rw [← eq, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel_left, ih,
        ← MulAut.mul_apply, ← map_mul, mul_inv_cancel_left]
  intro w
  apply foot_eq w (E.comp (D e h)) (MonoidHom.id _)
  intro x _
  change E (D e h (of x)) = of x
  obtain ⟨⟨i,g⟩ | b, rfl⟩ := e.surjective x
  · rw [D_cell, equiv, e0, S_cell]
  · rw [D_rest, eb]

variable {r : X → X → Prop} (wf : WellFounded r) (hr : ∀ n, Ready e r (h n))

include e0 eb eq wf hr in
private theorem DE : Function.RightInverse E (D e h) := by
  let A := (D e h).comp E
  have zero (i : X) : A (cell e i 1) = cell e i 1 := by
    rw [MonoidHom.comp_apply, e0, D_one]
  have spare (x : X) : A (rest e x) = rest e x := by
    rw [MonoidHom.comp_apply, eb, D_rest]
  have comm (n : ℕ) (w : FreeGroup X) : A (Q e h (of n) w) = Q e h (of n) (A w) := by
    rw [MonoidHom.comp_apply, eq, D_eq e h hr]; rfl
  have rows (i : X) : ∀ g, A (cell e i g) = cell e i g := by
    induction i using wf.induction with
    | h i ih =>
      have central (n : ℕ) : A (h n (cell e i 1)) = h n (cell e i 1) := by
        apply (hr n).prior i A (MonoidHom.id _)
        · intro j k hk
          rcases hk with rfl | hj
          · exact zero j
          · exact ih j hj k
        · exact spare
      have step (n : ℕ) (g : Γ) :
          Q e h (of n) (cell e i g) = h n (cell e i (of n * g)) := by
        rw [Q_of, MulAut.mul_apply, S_step]
      apply walk (fun g => A (cell e i g) = cell e i g) (zero i)
      · intro n g hg
        by_cases hng : of n * g = 1
        · rw [hng, zero]
        have a := comm n (cell e i g)
        rwa [hg, step, (hr n).fixed _ _ hng] at a
      · intro n g hg
        apply (Q e h (of n)).injective
        rw [← comm, step, mul_inv_cancel_left]
        by_cases hg1 : g = 1
        · rw [hg1]; exact central n
        · rw [(hr n).fixed _ _ hg1, hg]
  intro w
  apply foot_eq w A (MonoidHom.id _)
  intro x _
  obtain ⟨⟨i,g⟩ | b, rfl⟩ := e.surjective x
  · exact rows i g
  · exact spare b

include wf hr in
theorem simultaneous :
    ∃ d : AutF X, ∀ n, h n =
      d * freeGroupCongr (perm e n) * d⁻¹ * (freeGroupCongr (perm e n))⁻¹ := by
  obtain ⟨E', h0, hb, he⟩ := inverse_map e h wf hr
  let d : AutF X := {
    toFun := D e h
    invFun := E'
    left_inv := ED e h E' h0 hb he
    right_inv := DE e h E' h0 hb he wf hr
    map_mul' := (D e h).map_mul }
  refine ⟨d, fun n => ?_⟩
  have hd : d * S e (of n) = Q e h (of n) * d := by
    ext w
    exact D_eq e h hr n _
  rw [Q_of, S_of] at hd
  rw [hd, mul_inv_cancel_right, mul_inv_cancel_right]

end Bergman
