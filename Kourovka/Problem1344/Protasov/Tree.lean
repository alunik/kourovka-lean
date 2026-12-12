import Protasov.Basic

/-! Cutting a single edge in the Cayley tree via the universal property of the free group. -/
namespace Protasov

noncomputable section
open FreeGroup

/-- Walk backwards across a positive edge labelled k. Toggle the bit only
on the edge starting at x with label n. -/
private def back (x : G) (n k : ℕ) : Equiv.Perm (G × Bool) := by
  classical
  exact {
    toFun := fun p =>
      (p.1 * (of k)⁻¹, if p.1 * (of k)⁻¹ = x ∧ k = n then !p.2 else p.2)
    invFun := fun p => (p.1 * of k, if p.1 = x ∧ k = n then !p.2 else p.2)
    left_inv := by
      rintro ⟨g,a⟩
      by_cases h : g * (of k)⁻¹ = x ∧ k = n
      · obtain ⟨h₁,rfl⟩ := h
        simp [h₁]
        rw [← h₁]
        simp
      · simp [h]
    right_inv := by
      rintro ⟨g,a⟩
      by_cases h : g = x ∧ k = n <;> simp [h]
  }

/-- Compare a lifted walk backwards to the identity with a fixed reference.
The arbitrary reference avoids any need for explicit reduced words. -/
private def side (x : G) (n : ℕ) (y : G) : Bool := by
  classical
  exact decide (lift (back x n) y (y, false) = lift (back x n) x (x, true))

private theorem side_base (x : G) (n : ℕ) : side x n x = false := by
  simp [side]

private theorem side_tip (x : G) (n : ℕ) : side x n (x * of n) = true := by
  simp [side, Equiv.Perm.mul_apply, back]

private theorem side_step (x : G) (n : ℕ) (y : G) (k : ℕ)
    (h : ¬(y = x ∧ k = n)) : side x n (y * of k) = side x n y := by
  simp [side, Equiv.Perm.mul_apply, back, h]

/-- A word can cross only edges carrying labels below a bound depending on it. -/
private theorem eventually_same (g : G) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ x y : G, side x n (y * g) = side x n y := by
  induction g using FreeGroup.induction_on with
  | one => exact ⟨0, fun n _ x y => by simp⟩
  | of k =>
    refine ⟨k+1, fun n hn x y => side_step x n y k ?_⟩
    omega
  | inv_of k ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m, fun n hn x y => ?_⟩
    simpa using (hm n hn x (y * (of k)⁻¹)).symm
  | mul g h ig ih =>
    obtain ⟨mg,hg⟩ := ig
    obtain ⟨mh,hh⟩ := ih
    refine ⟨max mg mh, fun n hn x y => ?_⟩
    rw [← mul_assoc, hh n (le_of_max_le_right hn), hg n (le_of_max_le_left hn)]

theorem exists_separable : ∃ t : Request → ℕ, Separable t := by
  classical
  choose m hm using eventually_same
  obtain ⟨code, hc⟩ := Countable.exists_injective_nat Request
  let t : Request → ℕ := fun r => Nat.pair (code r) (Finset.univ.sup fun j => m (r.2 j))
  have inj : Function.Injective t := by
    intro p q hpq
    exact hc (Nat.pair_eq_pair.mp hpq).1
  have low (r : Request) (j : Fin 4) : m (r.2 j) ≤ t r :=
    (Finset.le_sup (f := fun j => m (r.2 j)) (Finset.mem_univ j)).trans
      (Nat.right_le_pair _ _)
  refine ⟨t, ?_⟩
  intro S hS
  obtain ⟨s, hs, hmax⟩ := S.exists_max_image (fun a => t a.2) hS
  refine ⟨s, hs, side s.1 (t s.2), side_tip _ _, ?_, ?_⟩
  · intro j
    exact (hm _ _ (low s.2 j) _ _).trans (side_base _ _)
  · intro a ha hne j
    have h : ¬(a.1 = s.1 ∧ t a.2 = t s.2) := fun e => hne (Prod.ext e.1 (inj e.2))
    exact (hm _ _ ((low a.2 j).trans (hmax a ha)) s.1 a.1).trans
      (side_step _ _ _ _ h).symm

end
end Protasov
