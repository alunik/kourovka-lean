import Mathlib

/-! Rational lines and the hyperbolic automorphism in Kourovka 5.5. -/
set_option autoImplicit false

namespace K55
open Filter Function

abbrev Plane := ℚ × ℚ

def rot (v : Plane) : Plane := (2 * v.1 + v.2, v.1 + v.2)

theorem rot_injective : Injective rot := by
  intro u v h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [rot] at h₁ h₂
  ext <;> linarith

@[simp] theorem rot_zero : rot 0 = 0 := by simp [rot, Prod.ext_iff]

def rotate (n : ℕ) : Plane →ₗ[ℚ] Plane where
  toFun := rot^[n]
  map_add' := by
    intro x y
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [iterate_succ_apply', ih]
      ext <;> simp [rot] <;> ring
  map_smul' := by
    intro c x
    change rot^[n] (c • x) = c • rot^[n] x
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [iterate_succ_apply', ih]
      ext <;> simp [rot] <;> ring

theorem rotate_injective (n : ℕ) : Injective (rotate n) :=
  rot_injective.iterate n

def wedge (u v : Plane) : ℚ := u.1 * v.2 - u.2 * v.1

private theorem no_sqrt_five (r : ℚ) (h : r^2 = 5) : False := by
  have hirr := (show Nat.Prime 5 by norm_num).irrational_sqrt
  have he : (r : ℝ)^2 = (5 : ℕ) := by exact_mod_cast h
  have hh := Real.sqrt_sq_eq_abs (r : ℝ)
  rw [he] at hh
  exact hirr.ne_rat |r| (by simpa using hh)

theorem wedge_rot_ne {v : Plane} (hv : v ≠ 0) : wedge v (rot v) ≠ 0 := by
  intro h
  simp only [wedge, rot] at h
  have hn : v.2 ≠ 0 := by
    intro hz
    apply hv
    ext
    · change v.1 = 0
      rw [hz] at h
      nlinarith
    · exact hz
  apply no_sqrt_five ((2*v.1-v.2)/v.2)
  field_simp
  linarith

private theorem powers_form (n : ℕ) :
    ∃ a b : ℚ, 0 < a ∧ 0 ≤ b ∧
      ∀ v, rot^[n+1] v = (a*v.1 + b*v.2, b*v.1 + (a-b)*v.2) ∧ 0 < b := by
  induction n with
  | zero => exact ⟨2, 1, by norm_num, by norm_num, fun v => by
      norm_num [rot, Prod.ext_iff]⟩
  | succ n ih =>
    obtain ⟨a, b, ha, hb, h⟩ := ih
    refine ⟨2*a+b, a+b, by linarith, by linarith, ?_⟩
    intro v
    constructor
    · rw [iterate_succ_apply', (h v).1]
      ext <;> simp [rot] <;> ring
    · linarith

theorem wedge_iterate_ne {v : Plane} (hv : v ≠ 0) (n : ℕ) :
    wedge v (rot^[n+1] v) ≠ 0 := by
  obtain ⟨a, b, _, _, h⟩ := powers_form n
  rw [(h v).1]
  have eq : wedge v (a*v.1 + b*v.2, b*v.1 + (a-b)*v.2) = b * wedge v (rot v) := by
    simp [wedge, rot]
    ring
  rw [eq]
  exact mul_ne_zero (ne_of_gt (h v).2) (wedge_rot_ne hv)

theorem rotate_distinct {v : Plane} (hv : v ≠ 0) {n m : ℕ} (h : n < m) :
    wedge (rotate n v) (rotate m v) ≠ 0 := by
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 + n := ⟨m - (n + 1), by omega⟩
  have hu : rotate n v ≠ 0 := fun he => hv (rotate_injective n (he.trans (map_zero _).symm))
  rw [hk]
  change wedge (rotate n v) (rot^[k+1+n] v) ≠ 0
  rw [iterate_add_apply]
  exact wedge_iterate_ne hu k

/-- For a fixed rational vector the only possible repeated incidence
    with a fixed rational line is the zero orbit. -/
theorem avoid_line (v u : Plane) :
    ∀ᶠ n : ℕ in cofinite, ∀ t : ℚ, rotate n v = t • u → rotate n v = 0 := by
  by_cases hv : v = 0
  · subst v
    simp
  let S := {n : ℕ | ∃ t : ℚ, rotate n v = t • u}
  have aux {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (lt : i < j) : False := by
    obtain ⟨t, ht⟩ := hi
    obtain ⟨s, hs⟩ := hj
    apply rotate_distinct hv lt
    rw [ht, hs]
    simp [wedge]
    ring
  have hs : S.Subsingleton := by
    intro i hi j hj
    exact le_antisymm (le_of_not_gt (aux hj hi)) (le_of_not_gt (aux hi hj))
  filter_upwards [hs.finite.eventually_cofinite_notMem] with n hn t ht
  exact False.elim (hn ⟨t,ht⟩)

end K55
