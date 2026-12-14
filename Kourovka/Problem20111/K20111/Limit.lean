import K20111.Order

noncomputable section
open MvPowerSeries
namespace K20111

theorem deep_coeff {v w : V} {n : ℕ} :
    Deep n (v-w) ↔ ∀ i, ∀ a : Bool →₀ ℕ, a.degree < n → coeff a (v i) = coeff a (w i) := by
  constructor
  · intro h i a ha
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr ha) (h i))
  · intro h i
    apply nat_le_order
    intro a ha
    simp only [Pi.sub_apply, map_sub, h i a ha, sub_self]

theorem limitV (u : ℕ → V) (h : ∀ n, ∃ b, ∀ a ≥ b, Deep n (u (a+1) - u a)) :
    ∃ v : V, ∀ n, ∃ b, ∀ a ≥ b, Deep n (v - u a) := by
  choose b hb using h
  have step (n : ℕ) (j : Bool →₀ ℕ) (hj : j.degree < n) (i : Bool) (a : ℕ) (ha : b n ≤ a) :
      coeff j (u a i) = coeff j (u (b n) i) := by
    induction a, ha using Nat.le_induction with
    | base => rfl
    | succ a ha ih => exact (deep_coeff.mp (hb n a ha) i j hj).trans ih
  refine ⟨fun i j => coeff j (u (b (j.degree + 1)) i), fun n => ⟨b n, fun a ha => ?_⟩⟩
  apply deep_coeff.mpr
  intro i j hj
  let t := max (b (j.degree+1)) (b n)
  exact (step _ j (Nat.lt_succ_self _) i t (le_max_left _ _)).symm.trans
    ((step n j hj i t (le_max_right _ _)).trans (step n j hj i a ha).symm)

theorem deep_all {v w : V} (h : ∀ n, Deep n (v-w)) : v = w :=
  funext fun i => MvPowerSeries.ext fun j => deep_coeff.mp (h _) i j (Nat.lt_succ_self _)

theorem Deep.trans {v w u : V} {n : ℕ} (h : Deep n (v-w)) (k : Deep n (w-u)) :
    Deep n (v-u) := by simpa using h.add k

theorem Deep.symm {v w : V} {n : ℕ} (h : Deep n (v-w)) :
    Deep n (w-v) := by simpa using h.neg
end K20111
