import Mathlib

/-! Translation and the leading coefficient of a finite difference in the integral
permutation module. -/
namespace K1618
noncomputable section

variable {Q : Type*} [Group Q]

def translate (y : Q) : AddAut (Q →₀ ℤ) :=
  Finsupp.domCongr (Equiv.mulLeft y)

theorem translate_apply (y : Q) (v : Q →₀ ℤ) (x : Q) :
    translate y v x = v (y⁻¹ * x) := rfl

@[simp] theorem translate_single (y x : Q) (a : ℤ) :
    translate y (Finsupp.single x a) = Finsupp.single (y * x) a :=
  Finsupp.equivMapDomain_single (Equiv.mulLeft y) x a

@[simp] theorem translate_one (v : Q →₀ ℤ) : translate 1 v = v := by
  ext
  simp [translate_apply]

theorem translate_mul (y z : Q) (v : Q →₀ ℤ) :
    translate (y * z) v = translate y (translate z v) := by
  ext
  simp [translate_apply, mul_assoc]

def diffVec (y : Q) : ℕ → (Q →₀ ℤ)
  | 0 => Finsupp.single 1 1
  | n + 1 => translate y (diffVec y n) - diffVec y n

theorem diffVec_coeff {y : Q} (hy : ∀ j : ℕ, 0 < j → y ^ j ≠ 1) (n : ℕ) :
    diffVec y n (y ^ n) = 1 ∧ ∀ k : ℕ, n < k → diffVec y n (y ^ k) = 0 := by
  induction n with
  | zero =>
    refine ⟨by simp [diffVec], fun k hk ↦ ?_⟩
    exact Finsupp.single_eq_of_ne (hy k hk)
  | succ n ih =>
    constructor
    · rw [diffVec, Finsupp.sub_apply, translate_apply, ih.2 _ (Nat.lt_succ_self _),
        pow_succ', inv_mul_cancel_left, ih.1, sub_zero]
    · rintro (_ | k) hk
      · omega
      rw [diffVec, Finsupp.sub_apply, translate_apply, ih.2 (k+1) (by omega),
        pow_succ', inv_mul_cancel_left, ih.2 k (by omega), sub_zero]

def mass (Q : Type*) : (Q →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℤ)

omit [Group Q] in
@[simp] theorem mass_single (x : Q) (a : ℤ) :
    mass Q (Finsupp.single x a) = a :=
  Finsupp.liftAddHom_apply_single (fun _ => AddMonoidHom.id ℤ) x a

@[simp] theorem mass_translate (y : Q) (v : Q →₀ ℤ) : mass Q (translate y v) = mass Q v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | single x z => simp
  | add v w hv hw => rw [map_add, map_add, map_add, hv, hw]

@[simp] theorem mass_diffVec (y : Q) (n : ℕ) : mass Q (diffVec y (n+1)) = 0 := by
  rw [diffVec, map_sub, mass_translate, sub_self]

end
end K1618
