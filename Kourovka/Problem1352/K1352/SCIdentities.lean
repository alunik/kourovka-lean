import K1352.SCTheory
import Mathlib.GroupTheory.Exponent
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace K1352.GroupWord

variable {A X : Type} [AddCommGroup A] [AddCommGroup X]

def letters : GroupWord ℕ → Finset ℕ
  | .var i => {i}
  | .plus u v => u.letters ∪ v.letters
  | .neg u => u.letters

def coeff : GroupWord ℕ → ℕ → ℤ
  | .var j, i => if j = i then 1 else 0
  | .plus u v, i => u.coeff i + v.coeff i
  | .neg u, i => -u.coeff i

theorem eval_single (w : GroupWord ℕ) (i : ℕ) (x : A) :
    w.eval (· + ·) (-·) (fun j => if j = i then x else 0) = w.coeff i • x := by
  induction w with
  | var j => by_cases h : j = i <;> simp [eval, coeff, h]
  | plus u v hu hv => simp only [eval, hu, hv, coeff, add_zsmul]
  | neg u hu => simp only [eval, hu, coeff, neg_zsmul]

theorem eval_sum (w : GroupWord ℕ) (v : ℕ → A) (s : Finset ℕ)
    (hs : w.letters ⊆ s) :
    w.eval (· + ·) (-·) v = ∑ i ∈ s, w.coeff i • v i := by
  induction w with
  | var j =>
    have hj : j ∈ s := hs (by simp [letters])
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp [eval, coeff]
    · intro i _ hi
      simp [coeff, Ne.symm hi]
  | plus l r hl hr =>
    obtain ⟨h₁,h₂⟩ := Finset.union_subset_iff.mp hs
    simp only [eval, coeff, add_zsmul, Finset.sum_add_distrib, hl h₁, hr h₂]
  | neg l hl =>
    simp only [eval, coeff, neg_zsmul, Finset.sum_neg_distrib, hl hs]

private theorem zkill_iff (m : ℤ) (x : A) : m • x = 0 ↔ m.natAbs • x = 0 := by
  cases m with
  | ofNat n => exact iff_of_eq (congrArg (· = 0) (natCast_zsmul x n))
  | negSucc n =>
    change (-((n+1 : ℕ) : ℤ)) • x = 0 ↔ (n+1) • x = 0
    rw [neg_zsmul, neg_eq_zero, natCast_zsmul]

private theorem zkill_transfer (hX : ∀ x : X, AddMonoid.exponent A • x = 0)
    {m : ℤ} (hA : ∀ a : A, m • a = 0) (x : X) : m • x = 0 := by
  apply (zkill_iff m x).mpr
  obtain ⟨k,hk⟩ := AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero
    (fun a : A => (zkill_iff m a).mp (hA a))
  rw [hk, mul_nsmul, hX, smul_zero]

/-- Any abelian group killed by the exponent of A satisfies every identity of A. -/
theorem transfer (hX : ∀ x : X, AddMonoid.exponent A • x = 0)
    (l r : GroupWord ℕ)
    (h : ∀ v : ℕ → A, l.eval (· + ·) (-·) v = r.eval (· + ·) (-·) v)
    (v : ℕ → X) : l.eval (· + ·) (-·) v = r.eval (· + ·) (-·) v := by
  rw [l.eval_sum v (l.letters ∪ r.letters) Finset.subset_union_left,
      r.eval_sum v (l.letters ∪ r.letters) Finset.subset_union_right]
  apply Finset.sum_congr rfl
  intro i _
  have hcoeff : ∀ a : A, (l.coeff i - r.coeff i) • a = 0 := by
    intro a
    rw [sub_zsmul, add_neg_eq_zero, ← eval_single, ← eval_single]
    exact h _
  have hx := zkill_transfer hX hcoeff (v i)
  rwa [sub_zsmul, add_neg_eq_zero] at hx

end K1352.GroupWord
