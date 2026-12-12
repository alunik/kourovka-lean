import Kourovka1490.Power

/-! The additive operator calculation and the sum of all bracket patterns. -/

namespace Kourovka1490.Power

open Finset

variable {A : Type*} [AddCommGroup A]

/-- Successive powers of D applied to v. -/
def iter (D : A →+ A) (v : A) (i : ℕ) : A :=
  match i with
  | 0 => v
  | k+1 => iter D (D v) k

/-- Successive powers of 1+D applied to v. -/
def orbit (D : A →+ A) (v : A) : ℕ → A
  | 0 => v
  | i+1 => orbit D v i + D (orbit D v i)

theorem iter_eq (D : A →+ A) (v : A) (n : ℕ) :
    iter D v n = D^[n] v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [iter, ih, Function.iterate_succ_apply]

theorem orbit_eq (D : A →+ A) (v : A) (n : ℕ) :
    orbit D v n = (fun x => x + D x)^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit, ih, Function.iterate_succ_apply']

theorem orbit_zero (D : A →+ A) (n : ℕ) : orbit D 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [orbit, ih]

theorem map_orbit (D : A →+ A) (v : A) (n : ℕ) :
    D (orbit D v n) = orbit D (D v) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit, map_add, ih, orbit]

theorem diff_orbit (D : A →+ A) (v : A) : diff (orbit D v) = orbit D (D v) := by
  funext n
  simp [diff, orbit, map_orbit]

theorem degree_orbit (D : A →+ A) {v : A} {d : ℕ} (h : iter D v (d+1) = 0) :
    Degree d (orbit D v) := by
  induction d generalizing v with
  | zero =>
    change D v = 0 at h
    change ∀ i, orbit D v (i+1) = orbit D v i
    intro i
    rw [orbit, map_orbit, h, orbit_zero, add_zero]
  | succ d ih =>
    change Degree d (diff (orbit D v))
    rw [diff_orbit]
    exact ih (v := D v) h

theorem coeff_orbit (D : A →+ A) (v : A) (n : ℕ) :
    coeff (orbit D v) n = iter D v n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [coeff, diff_orbit, ih, iter]

theorem iter_torsion (D : A →+ A) {p : ℕ} {v : A} (h : p • v = 0) (n : ℕ) :
    p • iter D v n = 0 := by
  induction n generalizing v with
  | zero => exact h
  | succ n ih =>
    apply ih (v := D v)
    rw [← map_nsmul, h, map_zero]

theorem orbit_prime {p : ℕ} (hp : p.Prime) (D : A →+ A) (v : A)
    (hD : iter D v p = 0) :
    orbit D v p = ∑ i ∈ range p, p.choose i • iter D v i := by
  have e := newton (degree_orbit D (v := v) (d := p-1)
    (by rw [Nat.sub_add_cancel hp.pos]; exact hD)) p
  simpa only [Nat.sub_add_cancel hp.pos, coeff_orbit] using e

/-- Isolate the first difference. Subsequent differences have order dividing p
in the descending induction below. -/
theorem kill_step {p : ℕ} (hp : p.Prime) (D : A →+ A) (v : A)
    (hD : iter D v p = 0) (hT : orbit D v p = v) (h : p • D (D v) = 0) :
    p • D v = 0 := by
  have hp2 := hp.two_le
  have hs := orbit_prime hp D v hD
  have hr : range p = range (p-2+1+1) := by congr 1; omega
  rw [hT, hr, sum_range_succ', sum_range_succ'] at hs
  have hz : (∑ i ∈ range (p-2), p.choose (i+1+1) • iter D v (i+1+1)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have : i < p-2 := mem_range.mp hi
    apply choose_kills hp (by omega) (by omega)
    exact iter_torsion D h i
  rw [hz, zero_add] at hs
  have hv : v = p • D v + v := by simpa [iter] using hs
  exact add_right_cancel (hv.symm.trans (zero_add v).symm)

/-- If (1+D)^p = 1 and D^p = 0, p kills the image of D. -/
theorem kill_image {p : ℕ} (hp : p.Prime) (D : A →+ A)
    (hD : ∀ v, iter D v p = 0) (hT : ∀ v, orbit D v p = v) (v : A) :
    p • D v = 0 := by
  suffices aux : ∀ n w, iter D w n = 0 → p • D w = 0 from aux p v (hD v)
  intro n
  induction n with
  | zero =>
    intro w hw
    change w = 0 at hw
    simp [hw]
  | succ n ih =>
    intro w hw
    exact kill_step hp D w (hD w) (hT w) (ih (D w) hw)

/-- The linear part of the norm product. -/
theorem linear_sum {p : ℕ} (hp : p.Prime) (D : A →+ A) (v : A)
    (hD : iter D v p = 0) (h : p • D v = 0) :
    ∑ i ∈ range p, orbit D v i = p • v + iter D v (p-1) := by
  have hp2 := hp.two_le
  have hs := sum_newton (degree_orbit D (v := v) (d := p-1)
    (by rw [Nat.sub_add_cancel hp.pos]; exact hD)) p
  simp only [Nat.sub_add_cancel hp.pos, coeff_orbit] at hs
  rw [hs]
  have hr : range p = range (p-2+1+1) := by congr 1; omega
  rw [hr, sum_range_succ, sum_range_succ']
  have hz : (∑ i ∈ range (p-2), p.choose (i+1+1) • iter D v (i+1)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have : i < p-2 := mem_range.mp hi
    apply choose_kills hp (by omega) (by omega)
    exact iter_torsion D h i
  rw [hz, zero_add, show p-2+1+1=p by omega, show p-2+1=p-1 by omega]
  simp [iter]

/-- The columns record all entries at each used position. The two vanishing
rules express the filtration and torsion bounds on the resulting bracket. -/
structure Pattern (p : ℕ) (A : Type*) [AddCommGroup A] where
  cols : List (List ℕ)
  nonempty : ∀ bs ∈ cols, bs ≠ []
  nonlinear : 2 ≤ cols.flatten.length
  value : A
  killed : p • value = 0
  cutoff : p+1 < 2 * cols.flatten.length + cols.flatten.sum → value = 0

theorem pattern_zero {p : ℕ} (hp : p.Prime) (t : Pattern p A) :
    ordered t.cols p • t.value = 0 := by
  by_cases h : 2 * t.cols.flatten.length + t.cols.flatten.sum ≤ p+1
  · exact nonlinear_zero hp t.nonempty t.nonlinear h t.killed
  · rw [t.cutoff (by omega), smul_zero]

/-- The linear formula holds for any finite addition of grouped nonlinear
terms satisfying the two rules above. -/
theorem norm_formula {p : ℕ} (hp : p.Prime) (D : A →+ A)
    (hD : ∀ v, iter D v p = 0) (hT : ∀ v, orbit D v p = v) (v : A)
    {ι : Type*} (s : Finset ι) (t : ι → Pattern p A) :
    (∑ i ∈ range p, orbit D v i) + (∑ i ∈ s, ordered (t i).cols p • (t i).value)
      = p • v + iter D v (p-1) := by
  have hz : (∑ i ∈ s, ordered (t i).cols p • (t i).value) = 0 :=
    sum_eq_zero (fun i _ => pattern_zero hp (t i))
  rw [hz, add_zero]
  exact linear_sum hp D v (hD v) (kill_image hp D hD hT v)

end Kourovka1490.Power
