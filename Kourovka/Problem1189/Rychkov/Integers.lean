import Rychkov.Basic

set_option autoImplicit false

namespace Rychkov

universe u
variable {I : Type u}

/- Apply the natural-number divisions separately to the two parts of an integer.
   This gives the signed remainder without a convention for negative division. -/
private def tailNat (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n + 1 => tailNat a n / (n + 2)

private theorem tailNat_le (a n : ℕ) : tailNat a n ≤ a - n := by
  induction n with
  | zero => simp [tailNat]
  | succ n ih =>
    rw [tailNat]
    by_cases h : tailNat a n = 0
    · simp [h]
    · have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero h)
        (show 1 < n + 2 by omega)
      omega

private def tailInt (a : ℤ) (n : ℕ) : ℤ :=
  (tailNat a.toNat n : ℤ) - (tailNat (-a).toNat n : ℤ)

private def digit (a : ℤ) (n : ℕ) : ℤ :=
  ((tailNat a.toNat n % (n + 2) : ℕ) : ℤ) -
    ((tailNat (-a).toNat n % (n + 2) : ℕ) : ℤ)

private theorem digit_finite (x : I → ℤ) (n : ℕ) :
    (Set.range fun i => digit (x i) n).Finite := by
  refine (Set.finite_range
    (fun p : Fin (n + 2) × Fin (n + 2) => (p.1.val : ℤ) - (p.2.val : ℤ))).subset ?_
  rintro _ ⟨i, rfl⟩
  have h : 0 < n + 2 := by omega
  exact ⟨(⟨_, Nat.mod_lt (tailNat (x i).toNat n) h⟩,
    ⟨_, Nat.mod_lt (tailNat (-(x i)).toNat n) h⟩), rfl⟩

private theorem digit_zero (a : ℤ) (n : ℕ) (h : a.toNat + (-a).toNat ≤ n) :
    digit a n = 0 := by
  have hp : tailNat a.toNat n = 0 := by
    have := tailNat_le a.toNat n
    omega
  have hm : tailNat (-a).toNat n = 0 := by
    have := tailNat_le (-a).toNat n
    omega
  simp [digit, hp, hm]

private theorem tailInt_step (a : ℤ) (n : ℕ) :
    tailInt a n = digit a n + (n + 2) • tailInt a (n + 1) := by
  unfold tailInt digit
  rw [tailNat, tailNat, Int.nsmul_eq_mul, Int.mul_sub, sub_add_sub_comm]
  simp only [← Int.natCast_mul, ← Int.natCast_add, Nat.mod_add_div]

/-- Every integer function has an expansion with pointwise eventual zero digits. -/
theorem expand (x : I → ℤ) :
    ∃ w : ℕ → bounded I, Admissible w ∧
      ∃ t : ℕ → I → ℤ, Recurs (fun n => (w n : I → ℤ)) t ∧ t 0 = x := by
  refine ⟨fun n => ⟨fun i => digit (x i) n, digit_finite x n⟩, ?_,
    fun n i => tailInt (x i) n, ?_, ?_⟩
  · intro i
    exact ⟨(x i).toNat + (-(x i)).toNat, fun n h => digit_zero (x i) n h⟩
  · intro n
    funext i
    exact tailInt_step (x i) n
  · funext i
    exact Int.toNat_sub_toNat_neg (x i)

/- Induct on a bound for the support. Removing the first term shifts the
   initial multiplier by one. -/
private theorem solve_at (N k : ℕ) (f : ℕ → ℤ) (hf : ∀ n ≥ N, f n = 0) :
    ∃ y : ℕ → ℤ, ∀ n, y n = f n + (n + k) • y (n + 1) := by
  induction N generalizing k f with
  | zero =>
    refine ⟨fun _ => 0, fun n => ?_⟩
    simp [hf n (Nat.zero_le n)]
  | succ N ih =>
    obtain ⟨y, hy⟩ := ih (k + 1) (fun n => f (n + 1))
      (fun n hn => hf (n + 1) (Nat.succ_le_succ hn))
    refine ⟨fun n => Nat.casesOn (motive := fun _ => ℤ) n (f 0 + k • y 0) y, ?_⟩
    intro n
    cases n with
    | zero => simp
    | succ n =>
      change y n = f (n + 1) + (n.succ + k) • y (n + 1)
      rw [Nat.succ_add]
      exact hy n

/-- Evaluate an admissible sequence, solving backwards at each coordinate. -/
theorem evaluate (w : ℕ → bounded I) (hw : Admissible w) :
    ∃ t : ℕ → I → ℤ, Recurs (fun n => (w n : I → ℤ)) t := by
  have hs (i : I) : ∃ y : ℕ → ℤ, ∀ n, y n = (w n : I → ℤ) i + (n + 2) • y (n + 1) := by
    obtain ⟨N, hN⟩ := hw i
    exact solve_at N 2 (fun n => (w n : I → ℤ) i) hN
  refine ⟨fun n i => Classical.choose (hs i) n, ?_⟩
  intro n
  funext i
  exact Classical.choose_spec (hs i) n

end Rychkov
