import Mader.Basic

set_option autoImplicit false
universe u
namespace Mader

variable {A : Type u} [AddCommGroup A] {p : ℕ}

/-- A finite truncation of the series starting at index `n`. -/
private def truncSeries (p : ℕ) (t : ℕ → Seq A) : ℕ → ℕ → Seq A
  | 0, _ => 0
  | k + 1, n => t n + p • truncSeries p t k (n + 1)

private theorem truncSeries_stable (t : ℕ → Seq A) (k j n i : ℕ) (a : A)
    (hk : (p ^ k) • a = 0) :
    truncSeries p t (k + j) n i a = truncSeries p t k n i a := by
  induction k generalizing a n with
  | zero =>
    have hz : a = 0 := by simpa using hk
    simp [hz]
  | succ k ih =>
    have hk' : (p ^ k) • (p • a) = 0 := by
      rw [← mul_smul, ← pow_succ]
      exact hk
    simp only [Nat.succ_add, truncSeries, Pi.add_apply, Pi.smul_apply,
      AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply]
    have hi := ih (n+1) (p • a) hk'
    rw [map_nsmul, map_nsmul] at hi
    rw [hi]

/-- Pointwise finite summation gives the simultaneous tail recursions in the
endomorphism ring.  No convergence assumption is imposed on a map out of it. -/
private theorem solveSeries (ha : Primary p A) (t : ℕ → Seq A) :
    ∃ z : ℕ → Seq A, ∀ n, z n = t n + p • z (n+1) := by
  let k : A → ℕ := fun a => (ha a).choose
  have hk (a : A) : (p ^ k a) • a = 0 := (ha a).choose_spec
  let f : ℕ → ℕ → A → A := fun n i a => truncSeries p t (k a) n i a
  have hf (n i : ℕ) (a : A) (m : ℕ) (hm : k a ≤ m) :
      f n i a = truncSeries p t m n i a := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact (truncSeries_stable t (k a) j n i a (hk a)).symm
  have hfadd (n i : ℕ) (a b : A) : f n i (a+b) = f n i a + f n i b := by
    let m := k (a+b) + k a + k b
    rw [hf n i (a+b) m (by unfold m; omega), hf n i a m (by unfold m; omega),
      hf n i b m (by unfold m; omega), map_add]
  let z : ℕ → Seq A := fun n i =>
    { toFun := f n i
      map_zero' := by simp [f]
      map_add' := hfadd n i }
  refine ⟨z, ?_⟩
  intro n
  funext i
  apply AddMonoidHom.ext
  intro a
  change f n i a = (t n + p • z (n+1)) i a
  rw [hf n i a (k a+1) (Nat.le_succ _)]
  simp only [truncSeries, Pi.add_apply, Pi.smul_apply, AddMonoidHom.add_apply,
    AddMonoidHom.nsmul_apply]
  rfl

private theorem nextChoice (h : Map A)
    (bad : ∀ m : ℕ, ∃ x : Seq A, ∀ y : Seq A,
      (p ^ m) • h x ≠ p • ((p ^ m) • h y))
    (n : ℕ) (r : Seq A) :
    ∃ t : Seq A, ∀ y : Seq A,
      (p ^ n) • h (r + (p ^ n) • t) ≠ p • ((p ^ (n+n)) • h y) := by
  classical
  by_cases good : ∀ y : Seq A, (p ^ n) • h r ≠ p • ((p ^ (n+n)) • h y)
  · exact ⟨0, by simpa using good⟩
  obtain ⟨y, hy⟩ := not_forall.mp good
  have ey : (p ^ n) • h r = p • ((p ^ (n+n)) • h y) := not_not.mp hy
  obtain ⟨t, ht⟩ := bad (n+n)
  refine ⟨t, ?_⟩
  intro z hz
  rw [map_add, map_nsmul, smul_add, ← mul_smul, ← pow_add, ey] at hz
  apply ht (z-y)
  rw [map_sub, smul_sub, smul_sub]
  exact eq_sub_of_add_eq' hz

/-- The descending powers of `p` in the image of a map from the product
stabilize.  Only additivity of the map and primariness of the group are needed. -/
theorem stabilize (ha : Primary p A) (h : Map A) :
    ∃ m : ℕ, ∀ x : Seq A, ∃ y : Seq A, (p ^ m) • h x = p • ((p ^ m) • h y) := by
  classical
  by_contra no
  have bad (m : ℕ) : ∃ x : Seq A, ∀ y : Seq A,
      (p ^ m) • h x ≠ p • ((p ^ m) • h y) := by
    obtain ⟨x, hx⟩ := not_forall.mp (not_exists.mp no m)
    exact ⟨x, not_exists.mp hx⟩
  let chooseT (n : ℕ) (r : Seq A) := (nextChoice h bad n r).choose
  let r : ℕ → Seq A := Nat.rec (motive := fun _ => Seq A) 0
    (fun n v => v + (p ^ n) • chooseT n v)
  let t (n : ℕ) := chooseT n (r n)
  have step (n : ℕ) : r (n+1) = r n + (p ^ n) • t n := rfl
  have out (n : ℕ) (y : Seq A) :
      (p ^ n) • h (r (n+1)) ≠ p • ((p ^ (n+n)) • h y) :=
    (nextChoice h bad n (r n)).choose_spec y
  obtain ⟨z, hz⟩ := solveSeries ha t
  have split (n : ℕ) : z 0 = r n + (p ^ n) • z n := by
    induction n with
    | zero =>
      have h0 : r 0 = 0 := rfl
      rw [h0, pow_zero, one_smul, zero_add]
    | succ n ih =>
      rw [ih, hz n, smul_add, step, add_assoc, pow_succ, mul_smul]
  obtain ⟨n, hn⟩ := ha (h (z 0))
  rw [split (n+1), map_add, map_nsmul, smul_add, ← mul_smul, ← pow_add,
    ← Nat.add_assoc, pow_succ', mul_smul] at hn
  apply out n (-z (n+1))
  rw [map_neg, smul_neg, smul_neg]
  exact eq_neg_of_add_eq_zero_left hn

end Mader
