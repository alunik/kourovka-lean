import K196.Amalgam
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Tactic.Abel

/-!
# Splitting a rational function using a translation cocycle

The kernel coefficients are both invariant under L and of mean zero on
L-cosets. They vanish, so evaluation at the identity descends to a function
on the finite quotient. Subtracting its mean on L gives a zero-mean
primitive of the cocycle.
-/

namespace K196.Ns

variable {G Q : Type*} [Group G] [Group Q]
variable (L : Subgroup Q) [L.Normal] [Fintype L]

lemma sum_flip (f : Q → ℚ) (q : Q) :
    (∑ x : L, f (q * x.val)) = ∑ x : L, f (x.val * q) := by
  apply Fintype.sum_equiv (MulAut.conjNormal q : MulAut L).toEquiv
  intro x
  change f (q * x.val) = f (((MulAut.conjNormal q x : L) : Q) * q)
  rw [MulAut.conjNormal_apply, inv_mul_cancel_right]

lemma mean_zero {A : Bool → Subgroup G} (hA : ProperAmalgam A)
    (π : G →* Q) (z : Q → ℚ) (hz : ∀ q : Q, ∑ x : L, z (q * x.val) = 0)
    (c : G → Q → ℚ) (hc : ∀ g h q, c (g*h) q = c g q + c h (q * π g))
    (ha : ∀ g ∈ A true, ∀ q, c g q = 0)
    (hb : ∀ g ∈ A false, ∀ q, c g q = z (q * π g) - z q) (g : G) :
    ∀ q : Q, ∑ x : L, c g (x.val * q) = 0 := by
  have hz' (q : Q) : ∑ x : L, z (x.val * q) = 0 := (sum_flip L z q).symm.trans (hz q)
  have h₁ (q : Q) : ∑ x : L, c 1 (x.val * q) = 0 := by
    simp only [ha 1 (A true).one_mem, Finset.sum_const_zero]
  have h (a b : G) (q : Q) :
      (∑ x : L, c (a*b) (x.val * q)) =
        (∑ x : L, c a (x.val * q)) + ∑ x : L, c b (x.val * (q * π a)) := by
    simp only [hc, mul_assoc, Finset.sum_add_distrib]
  have hg : g ∈ A true ⊔ A false := by rw [hA.generate]; exact Subgroup.mem_top g
  rw [Subgroup.sup_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem a ha' =>
    intro q
    rcases ha' with ht | hf
    · simp only [ha a ht, Finset.sum_const_zero]
    · simp only [hb a hf, mul_assoc, Finset.sum_sub_distrib, hz', sub_self]
  | one => exact h₁
  | mul a b _ _ hia hib =>
    intro q
    rw [h, hia, hib, add_zero]
  | inv a _ hi =>
    intro q
    have ht := h a⁻¹ a q
    rw [inv_mul_cancel, h₁, hi, add_zero] at ht
    exact ht.symm

/-- A primitive on the quotient, normalized to have zero sum on each L-coset. -/
lemma primitive (π : G →* Q) (hp : Function.Surjective π)
    (c : G → Q → ℚ) (hc : ∀ g h q, c (g*h) q = c g q + c h (q * π g))
    (hzero : ∀ g : G, ∀ q : Q, ∑ x : L, c g (x.val * q) = 0)
    (hfix : ∀ k : G, π k = 1 → ∀ q : Q, ∀ x ∈ L, c k (q*x) = c k q) :
    ∃ u : Q → ℚ, (∀ q : Q, ∀ g : G, u (q * π g) = u q + c g q) ∧
      (∀ q : Q, ∑ x : L, u (q * x.val) = 0) := by
  have hL : (Fintype.card L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hker (k : G) (hk : π k = 1) (q : Q) : c k q = 0 := by
    have h := (sum_flip L (c k) q).trans (hzero k q)
    have hconst (x : L) := hfix k hk q x.val x.property
    simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hL
  have hdesc (a b : G) (h : π a = π b) (q : Q) : c a q = c b q := by
    have hk : π (b⁻¹ * a) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    have he := hc b (b⁻¹ * a) q
    rw [mul_inv_cancel_left, hker _ hk, add_zero] at he
    exact he
  let σ : Q → G := Function.surjInv hp
  have hσ (q : Q) : π (σ q) = q := Function.surjInv_eq hp q
  let t : Q → ℚ := fun q => c (σ q) 1
  have dt (q : Q) (g : G) : t (q * π g) = t q + c g q := by
    dsimp only [t]
    rw [hdesc (σ (q * π g)) (σ q * g) (by rw [hσ, map_mul, hσ]) 1, hc, one_mul, hσ]
  let b := (Fintype.card L : ℚ)⁻¹ * ∑ x : L, t x.val
  let u : Q → ℚ := fun q => t q - b
  have du (q : Q) (g : G) : u (q * π g) = u q + c g q := by
    dsimp only [u]
    rw [dt]
    abel
  have hu : ∑ x : L, u x.val = 0 := by
    dsimp only [u]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [b]
    rw [mul_inv_cancel_left₀ hL, sub_self]
  refine ⟨u, du, ?_⟩
  intro q
  rw [sum_flip L u]
  obtain ⟨g, rfl⟩ := hp q
  have hg := hzero g 1
  simp only [mul_one] at hg
  simp only [du, Finset.sum_add_distrib, hu, hg, add_zero]

theorem split_fixed {A : Bool → Subgroup G} (hA : ProperAmalgam A)
    (π : G →* Q) (hp : Function.Surjective π)
    (z : Q → ℚ) (hz : ∀ q : Q, ∑ x : L, z (q * x.val) = 0)
    (c : G → Q → ℚ) (hc : ∀ g h q, c (g*h) q = c g q + c h (q * π g))
    (ha : ∀ g ∈ A true, ∀ q, c g q = 0)
    (hb : ∀ g ∈ A false, ∀ q, c g q = z (q * π g) - z q)
    (hfix : ∀ k : G, π k = 1 → ∀ q : Q, ∀ x ∈ L, c k (q*x) = c k q) :
    ∃ u v : Q → ℚ, z = u + v ∧
      (∀ q : Q, ∀ d ∈ (A true).map π, u (q * d) = u q) ∧
      (∀ q : Q, ∑ x : L, u (q * x.val) = 0) ∧
      (∀ q : Q, ∀ d ∈ (A false).map π, v (q * d) = v q) ∧
      (∀ q : Q, ∑ x : L, v (q * x.val) = 0) := by
  obtain ⟨u, du, hu⟩ := primitive L π hp c hc (mean_zero L hA π z hz c hc ha hb) hfix
  refine ⟨u, z-u, ?_, ?_, hu, ?_, ?_⟩
  · abel
  · rintro q _ ⟨g, hg, rfl⟩
    rw [du, ha _ hg, add_zero]
  · rintro q _ ⟨g, hg, rfl⟩
    simp only [Pi.sub_apply, du, hb _ hg]
    abel
  · intro q
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hz, hu, sub_self]

end K196.Ns
