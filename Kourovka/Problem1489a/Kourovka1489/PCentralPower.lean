import Kourovka1489.PCentral

/-!
# Power maps on consecutive layers of the lower p-central series

For odd exponents the class-two collection formula also applies to the first
layer. On later layers, the relevant quotient is abelian for all exponents.
-/

namespace Kourovka1489.PCentral

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- The class-two power law for two elements commuting with their commutator. -/
theorem mul_pow_class_two {x y : G} (hx : Commute x ⁅y, x⁆) (hy : Commute y ⁅y, x⁆)
    (n : ℕ) : (x * y)^n = ⁅y, x⁆^(n.choose 2) * x^n * y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : y^n * x = ⁅y, x⁆^n * x * y^n := by
      rw [hy.commutatorElement_pow_left, commutatorElement_def]
      group
    have ht : x^n * ⁅y, x⁆^n = ⁅y, x⁆^n * x^n := ((hx.pow_left n).pow_right n).eq
    calc
      _ = ⁅y, x⁆^(n.choose 2) * x^n * (y^n * x) * y := by
        rw [pow_succ, ih]
        simp only [mul_assoc]
      _ = ⁅y, x⁆^(n.choose 2) * (x^n * ⁅y, x⁆^n) * x * y^n * y := by
        rw [hs]
        simp only [mul_assoc]
      _ = _ := by
        rw [ht, Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm n,
          pow_add, pow_succ x, pow_succ y]
        simp only [mul_assoc]

variable (p : ℕ) (D : Subgroup G) [D.Normal]

private theorem odd_choose_two (hp : Odd p) : p ∣ p.choose 2 := by
  obtain ⟨k, hk⟩ := hp
  refine ⟨k, ?_⟩
  rw [Nat.choose_two_right, show p-1 = k*2 by omega, ← mul_assoc,
    Nat.mul_div_cancel _ (by decide)]

/-- Mixed product law. Taking the second factor in F n gives the homomorphism
on layers. Taking the first factor a commutator will propagate the power law. -/
theorem pow_mul_mixed_mod {n : ℕ} {x y : G} (hx : x ∈ F p D n) (hy : y ∈ D)
    (ho : y ∈ F p D 1 ∨ Odd p) :
    QuotientGroup.mk' (F p D (n+2)) ((x*y)^p) =
      QuotientGroup.mk' (F p D (n+2)) (x^p * y^p) := by
  let f := QuotientGroup.mk' (F p D (n+2))
  change f ((x*y)^p) = f (x^p * y^p)
  simp only [map_pow, map_mul]
  rcases ho with hy1 | hp
  · have hc : Commute (f x) (f y) := by
      rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr (comm_F_one_le p D n
        (Subgroup.commutator_mem_commutator hx hy1))
    exact hc.mul_pow p
  · have hxy : ⁅y, x⁆ ∈ F p D (n+1) := by
      rw [← commutatorElement_inv]
      exact (F p D (n+1)).inv_mem (comm_mem_F_succ p D hx hy)
    have hc (d : G) (hd : d ∈ D) : Commute (f d) ⁅f y, f x⁆ := by
      apply Commute.symm
      rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement,
        ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr (comm_mem_F_succ p D hxy hd)
    have he : ⁅f y, f x⁆^p = 1 := by
      rw [← map_commutatorElement, ← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr (pow_mem_F_succ p D hxy)
    obtain ⟨q, hq⟩ := odd_choose_two p hp
    rw [mul_pow_class_two (hc x (F_le p D n hx)) (hc y hy), hq, pow_mul, he,
      one_pow, one_mul]

theorem pow_mul_mod {n : ℕ} (hn : 0 < n ∨ Odd p) {x y : G}
    (hx : x ∈ F p D n) (hy : y ∈ F p D n) :
    QuotientGroup.mk' (F p D (n+2)) ((x*y)^p) =
      QuotientGroup.mk' (F p D (n+2)) (x^p * y^p) :=
  pow_mul_mixed_mod p D hx (F_le p D n hy)
    (hn.imp_left fun h => F_anti p D (show 1 ≤ n from h) hy)

/-- Power homomorphism from one term into the quotient two terms down. -/
def powerHom {n : ℕ} (hn : 0 < n ∨ Odd p) :
    F p D n →* (G ⧸ F p D (n+2)) where
  toFun x := QuotientGroup.mk' (F p D (n+2)) (x.val ^ p)
  map_one' := by simp
  map_mul' x y := (pow_mul_mod p D hn x.property y.property).trans (map_mul _ _ _)

@[simp] theorem powerHom_apply {n : ℕ} (hn : 0 < n ∨ Odd p) (x : F p D n) :
    powerHom p D hn x = QuotientGroup.mk' (F p D (n+2)) (x.val ^ p) := rfl

theorem powerHom_eq_one {n : ℕ} (hn : 0 < n ∨ Odd p) {x : F p D n}
    (hx : x.val ∈ F p D (n+1)) : powerHom p D hn x = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (pow_mem_F_succ p D hx)

theorem le_powerHom_ker {n : ℕ} (hn : 0 < n ∨ Odd p) :
    (F p D (n+1)).subgroupOf (F p D n) ≤ (powerHom p D hn).ker :=
  fun _ hx => powerHom_eq_one p D hn hx

end Kourovka1489.PCentral
