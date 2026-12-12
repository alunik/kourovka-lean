import Roman.OrbitBase
import Roman.OrbitAP

/-! Restrict the time indices of the orbit to a progression. -/

open scoped Pointwise
namespace Roman.Orbit

variable {G : Type*} [Group G] {a t : G}

private theorem restrict_times (h : Free a t) (ic : IC G)
    (P : Set G) (hr : RatSet P) (hp : P ⊆ orbit a t) (hi : P.Infinite) :
    ∃ p l : ℤ, l ≠ 0 ∧ ∀ n : ℕ, sh a t (p + l * n) ∈ P := by
  let T := Set.range fun n : ℕ => t^n
  let I := T ∩ (P * T * {a⁻¹})
  have hI : RatSet I :=
    ic (RatSet.powers _) ((hr.mul (RatSet.powers _)).mul (RatSet.singleton _))
  have hIinf : I.Infinite := by
    intro hf
    apply hi
    apply (hf.image fun z => z * a * z⁻¹).subset
    intro y hy
    obtain ⟨n, rfl⟩ := hp hy
    refine ⟨t^n, ⟨⟨n, rfl⟩, ?_⟩, by simp only [sh, zpow_natCast]⟩
    refine ⟨_, ⟨_, hy, t^n, ⟨n, rfl⟩, rfl⟩, a⁻¹, rfl, ?_⟩
    change sh a t n * t^n * a⁻¹ = t^n
    simp only [sh, zpow_natCast]
    group
  have hIndex : ∀ z ∈ I, z * a * z⁻¹ ∈ P := by
    rintro _ ⟨⟨n, rfl⟩, _, ⟨y, hy, _, ⟨m, rfl⟩, rfl⟩, _, ha, he⟩
    simp only [Set.mem_singleton_iff] at ha
    subst_vars
    change y * t^m * a⁻¹ = t^n at he
    have he' : sh a t n * t^(n:ℤ) = y * t^(m:ℤ) := by
      simp only [sh, zpow_natCast, inv_mul_cancel_right]
      exact (mul_inv_eq_iff_eq_mul.mp he).symm
    have ey := (h.compare (sh_mem a t n) (orbit_le a t (hp hy)) he').2
    have hz : sh a t n ∈ P := ey.symm ▸ hy
    simpa only [sh, zpow_natCast] using hz
  obtain ⟨y, q, hq, hQ⟩ := rat_ap hI hIinf (by
    rintro _ ⟨⟨i, rfl⟩, -⟩ _ ⟨⟨j, rfl⟩, -⟩
    exact (Commute.refl t).pow_pow i j)
  obtain ⟨p, he⟩ := (show y ∈ T by simpa using (hQ 0).1)
  obtain ⟨m, hm⟩ := (show y*q ∈ T by simpa using (hQ 1).1)
  change t^p = y at he
  change t^m = y*q at hm
  let l := (m : ℤ) - p
  have ht : t^l = q := by
    rw [show l = -(p:ℤ) + m by unfold l; omega, zpow_add, zpow_neg,
      zpow_natCast, zpow_natCast, he, hm, inv_mul_cancel_left]
  refine ⟨p, l, ?_, fun n => ?_⟩
  · intro hl
    have heq : q^0 = q^1 := by simp [← ht, hl]
    exact Nat.zero_ne_one (hq heq)
  · unfold sh
    rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, he, ht]
    exact hIndex _ (hQ n)

theorem Free.line (h : Free a t) (ic : IC G) (hO : RatSet (orbit a t)) :
    ∃ (p l : ℤ) (x d : G), l ≠ 0 ∧ Function.Injective (fun n : ℕ => d^n) ∧
    ∀ n : ℕ, ∃ m : ℕ, sh a t (p + l * n) = x * d^m := by
  obtain ⟨x, d, hd, hP⟩ := rat_ap hO h.infinite
    (fun _ hx _ hy => h.cmt (orbit_le a t hx) (orbit_le a t hy))
  let P : Set G := Set.range fun m : ℕ => x * d^m
  have hr : RatSet P := by
    have he : P = {x} * Set.range (fun n : ℕ => d^n) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨m, rfl⟩
        exact ⟨x, rfl, _, ⟨m, rfl⟩, rfl⟩
      · rintro _ ⟨_, rfl, _, ⟨m, rfl⟩, rfl⟩
        exact ⟨m, rfl⟩
    rw [he]
    exact (RatSet.singleton _).mul (RatSet.powers _)
  have hp : P ⊆ orbit a t := by rintro _ ⟨m, rfl⟩; exact hP m
  have hi : P.Infinite := Set.infinite_range_of_injective
    (fun _ _ he => hd (mul_left_cancel he))
  obtain ⟨p, l, hl, ht⟩ := restrict_times h ic P hr hp hi
  refine ⟨p, l, x, d, hl, hd, fun n => ?_⟩
  obtain ⟨m, hm⟩ := ht n
  exact ⟨m, hm.symm⟩

end Roman.Orbit
