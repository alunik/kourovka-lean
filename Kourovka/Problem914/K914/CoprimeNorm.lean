import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Group

/-! # Coprime actions with factorized stabilizers

The abelian step uses a product over the order-p subgroups of a
rank-two elementary abelian group. It needs no splitting field.
-/

namespace K914.Coprime
open scoped Pointwise

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
private lemma mod_pow {G : Type*} [Group G] (g : G) (hg : g ^ p = 1) (n : ℕ) :
    g ^ (n % p) = g ^ n := by
  calc
    g ^ (n % p) = g ^ (n % p) * (g ^ p) ^ (n / p) := by rw [hg, one_pow, mul_one]
    _ = g ^ n := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

section Norm

variable {W : Type*} [CommGroup W]

private lemma orbit_prod_fixed (f : MulAut W) (hf : f ^ p = 1) (w : W) :
    f (∏ j : ZMod p, (f ^ j.val) w) = ∏ j : ZMod p, (f ^ j.val) w := by
  rw [map_prod]
  apply Fintype.prod_equiv (Equiv.addRight 1)
  intro j
  change (f * f ^ j.val) w = (f ^ (j + 1).val) w
  rw [ZMod.val_add, ZMod.val_one, mod_pow f hf, pow_succ']

private lemma norm_identity (z y : MulAut W) (hz : z ^ p = 1)
    (hzy : Commute z y) (hfix : ∀ w, z w = w → w = 1) (w : W) :
    (∏ i : ZMod p, ∏ j : ZMod p, ((z ^ i.val * y) ^ j.val) w) = w ^ p := by
  classical
  rw [Finset.prod_comm, Finset.prod_eq_single (0 : ZMod p)]
  · simp [ZMod.card]
  · intro j _ hj
    have h := hfix ((∏ i : ZMod p, (z ^ i.val) ((y ^ j.val) w)))
      (orbit_prod_fixed z hz ((y ^ j.val) w))
    refine Eq.trans ?_ h
    apply Fintype.prod_equiv (Equiv.mulRight₀ j hj)
    intro i
    change ((z ^ i.val * y) ^ j.val) w = (z ^ (i * j).val) ((y ^ j.val) w)
    rw [(hzy.pow_left _).mul_pow, ← pow_mul, ZMod.val_mul, mod_pow z hz]
    rfl
  · simp

end Norm


section Norm

variable {W : Type*} [CommGroup W]

private lemma fixed_pow (f : MulAut W) {w : W} (h : f w = w) (n : ℕ) :
    (f ^ n) w = w := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, h]

private lemma fixed_of_fixed_pow (z : MulAut W) (hz : z ^ p = 1) (i : ZMod p) (hi : i ≠ 0)
    {w : W} (hw : (z ^ i.val) w = w) : z w = w := by
  have heq : (z ^ i.val) ^ (i⁻¹).val = z := by
    rw [← pow_mul, ← mod_pow z hz, ← ZMod.val_mul, mul_inv_cancel₀ hi, ZMod.val_one, pow_one]
  exact heq ▸ fixed_pow _ hw (i⁻¹).val

/-- An order-p element acting without nontrivial fixed points is incompatible
with a commuting order-p element having the indicated split stabilizers. -/
lemma norm_obstruction [Finite W] (hW : ¬ p ∣ Nat.card W)
    (z y : MulAut W) (hz : z ^ p = 1) (hy : y ^ p = 1)
    (hzy : Commute z y) (hfix : ∀ w, z w = w → w = 1)
    (hs : ∀ i : ℕ, ∀ w, (z ^ i * y) w = w → (z ^ i) w = w) :
    y = 1 := by
  classical
  have hyn (w : W) : (∏ j : ZMod p, (y ^ j.val) w) = w ^ p := by
    have he := norm_identity z y hz hzy hfix w
    rw [Finset.prod_eq_single (0 : ZMod p)] at he
    · simpa using he
    · intro i _ hi
      have hpw : (z ^ i.val * y) ^ p = 1 := by
        rw [(hzy.pow_left _).mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow,
          hy, one_mul]
      exact hfix _ (fixed_of_fixed_pow z hz i hi (hs _ _ (orbit_prod_fixed _ hpw w)))
    · simp
  apply MulEquiv.ext
  intro w
  obtain ⟨u, hu⟩ := (powCoprime (hp.out.coprime_iff_not_dvd.mpr hW).symm).surjective w
  rw [powCoprime_apply] at hu
  rw [← hu, ← hyn, MulAut.one_apply]
  exact orbit_prod_fixed _ hy u

end Norm
end K914.Coprime
