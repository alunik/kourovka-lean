import K126.Hyperplane
import K126.Descent

/-! Witness to failure of the p-group assertion, in the image of the normal closure. -/
set_option autoImplicit false
noncomputable section
namespace K126
open Subgroup

private theorem bpow (A : Action) (m : ℕ) (v : V) :
    A.ρ (b ^ m) v 0 = (2 : k) ^ m * v 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', map_mul, LinearEquiv.mul_apply, A.at_b, ite_eq_left rfl, ih, pow_succ', mul_assoc]

private theorem two (i : ℕ) : (2 : k) ^ (7 ^ i) = 2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih]
    decide

private theorem back (A : Action) (v : V) : A.ρ a⁻¹ v 0 = v 1 := by
  have e := A.at_a (A.ρ a⁻¹ v) 1
  rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, sub_self] at e
  exact e.symm

theorem ofCharge (d : Charge) : Counterexample := by
  apply descend d.H d.seven d.permute
  have ex : ∃ w ∈ R, d.φ w 1 ≠ 0 := ⟨a ^ 343, memR concrete.shift, d.power a concrete.shift 1⟩
  obtain ⟨w, hw, hw1⟩ := ex
  -- (D-2I) removes coordinate zero and leaves coordinate one nonzero.
  let y := (b * w * b⁻¹) * (w ^ 2)⁻¹
  have hn : b * w * b⁻¹ ∈ R := Subgroup.Normal.conj_mem w hw b
  have hy : y ∈ R := R.mul_mem hn (R.inv_mem (R.pow_mem hw 2))
  have ey (j : k) : d.φ y j =
      (if j = 0 then 2 else if j = 1 then 4 else 1) * d.φ w j - 2 * d.φ w j := by
    unfold y
    rw [d.mul hn (R.inv_mem (R.pow_mem hw 2)), d.inv (R.pow_mem hw 2),
      Pi.add_apply, Pi.neg_apply, d.conj b hw, concrete.at_b, d.pow hw, Nat.cast_ofNat, sub_eq_add_neg]
  have hy0 : d.φ y 0 = 0 := by rw [ey, ite_eq_left rfl, sub_self]
  have hy1 : d.φ y 1 ≠ 0 := by
    rw [ey, ite_eq_right (show (1 : k) ≠ 0 by decide), ite_eq_left rfl, ← sub_mul]
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact mul_ne_zero (by decide) hw1
  refine ⟨y, ⟨hy, hy0⟩, a⁻¹, ?_⟩
  let z := a⁻¹ * y * (a⁻¹)⁻¹
  have hz : z ∈ R := Subgroup.Normal.conj_mem _ hy _
  have hz0 : d.φ z 0 ≠ 0 := by
    unfold z
    rw [d.conj _ hy, back]
    exact hy1
  intro i h
  let t := b ^ (7 ^ i)
  have ht : t * z * t⁻¹ ∈ R := Subgroup.Normal.conj_mem _ hz _
  have e : d.φ (t * z * t⁻¹ * z⁻¹) 0 = 0 := h.2
  rw [d.mul ht (R.inv_mem hz), d.conj _ hz, d.inv hz, Pi.add_apply, Pi.neg_apply,
      bpow, two, two_mul, add_assoc, add_neg_cancel, add_zero] at e
  exact hz0 e

end K126
