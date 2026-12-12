import K2148.Orientation
import K2148.CommAxis
import K2148.AxisCosets
import K2148.Deep
import Mathlib.Algebra.Order.Ring.Abs

/-! Finite cyclic covers of the commensurator and existence of a central power. -/
namespace K2148

variable {G : Type} [Group G]

/-- Iterating the conjugacy raises both exponents to the same power. -/
private theorem iterate_conj {a g : G} {i j : ℤ} (he : g * a ^ i * g⁻¹ = a ^ j)
    (k : ℕ) : g ^ k * a ^ (i ^ k) * (g ^ k)⁻¹ = a ^ (j ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = g * (g^k * a^(i^k*i) * (g^k)⁻¹) * g⁻¹ := by
        rw [pow_succ i, pow_succ' g]
        group
      _ = a^(j^(k+1)) := by
        rw [zpow_mul, ← conj_zpow, ih, ← zpow_mul, mul_comm (j^k) i, zpow_mul,
          ← conj_zpow, he, ← zpow_mul, pow_succ' j]

private theorem oriented_commute {a g : G} (hi : ∀ i : ℤ, a^i = 1 → i = 0)
    (ho : Orientation a) (hg : g ∈ CommAxis a)
    (hp : ∃ k : ℕ, 0 < k ∧ ∃ j : ℤ, g^k = a^j) :
    ∃ n : ℕ, 0 < n ∧ Commute (a^n) g := by
  obtain ⟨n, j, hn, he⟩ :
      ∃ n : ℕ, ∃ j : ℤ, 0 < n ∧ g * a ^ (n : ℤ) * g⁻¹ = a ^ j := by
    obtain ⟨i,j,hi',_,hg'⟩ := mem_CommAxis.mp hg
    by_cases h : 0 < i
    · exact ⟨i.toNat,j,by omega,by rwa [Int.toNat_of_nonneg h.le]⟩
    · refine ⟨(-i).toNat,-j,by omega,?_⟩
      rw [Int.toNat_of_nonneg (by omega), zpow_neg, zpow_neg, ← hg']
      group
  obtain ⟨k,hk,l,hl⟩ := hp
  have he' := iterate_conj he k
  have hc := ((Commute.refl a).zpow_left l).zpow_right ((n : ℤ)^k)
  rw [hl, hc.eq, mul_inv_cancel_right] at he'
  have heq : (n : ℤ) ^ k = j ^ k :=
    sub_eq_zero.mp (hi _ (by rw [zpow_sub, he', mul_inv_cancel]))
  have hj : j = n := by
    rcases (pow_eq_pow_iff_of_ne_zero hk.ne').mp heq with h | ⟨h,_⟩
    · exact h.symm
    · have hj : j = -(n : ℤ) := by omega
      rw [hj, zpow_neg, zpow_natCast] at he
      exact (ho g n hn he).elim
  rw [hj, zpow_natCast] at he
  exact ⟨n, hn, (show Commute g (a ^ n) from mul_inv_eq_iff_eq_mul.mp he).symm⟩

private theorem common_power {a : G} {H : Subgroup G}
    (h : ∀ g ∈ H, ∃ n : ℕ, 0 < n ∧ Commute (a^n) g)
    (S : Set G) (hS : S.Finite) :
    ∃ m : ℕ, 0 < m ∧ ∀ s ∈ S, s ∈ H → Commute (a^m) s := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert s S _ _ ih =>
    obtain ⟨m,hm,hc⟩ := ih
    by_cases hs : s ∈ H
    · obtain ⟨n,hn,hcn⟩ := h s hs
      refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
      intro t ht hH
      rcases Set.mem_insert_iff.mp ht with rfl | ht
      · rw [mul_comm, pow_mul]
        exact hcn.pow_left m
      · rw [pow_mul]
        exact (hc t ht hH).pow_left n
    · refine ⟨m, hm, ?_⟩
      intro t ht hH
      exact hc t ((Set.mem_insert_iff.mp ht).resolve_left (by rintro rfl; exact hs hH)) hH

/-- With no orientation reversals, a finite cyclic cover provides a central
positive power generating a finite-index subgroup of the commensurator. -/
theorem oriented_power {a : G} (hi : ∀ i : ℤ, a^i = 1 → i = 0) (ho : Orientation a)
    (hf : ∃ S : Set G, S.Finite ∧ ∀ g ∈ CommAxis a, ∃ i : ℤ, ∃ s ∈ S, g = a^i * s) :
    ∃ m : ℕ, 0 < m ∧ ∃ hh : a^m ∈ CommAxis a, Direction (CommAxis a) (a^m) ∧
      (Subgroup.zpowers (⟨a^m,hh⟩ : CommAxis a)).FiniteIndex := by
  have ha : a ∈ CommAxis a := mem_CommAxis_of_commute (Commute.refl a)
  have hf' := cyclic_cover_index ha hf
  obtain ⟨S,hS,hc⟩ := hf
  obtain ⟨m,hm,hcomm⟩ := common_power (H := CommAxis a)
    (fun _ hg => oriented_commute hi ho hg (cyclic_power_mem ha hf' hg)) S hS
  have hh := (CommAxis a).pow_mem ha m
  have hm' : (Subgroup.zpowers (⟨a^m,hh⟩ : CommAxis a)).FiniteIndex :=
    cyclic_index_pow hf' hm
  refine ⟨m, hm, hh, ⟨hh, ?_⟩, hm'⟩
  intro g hg
  refine ⟨?_, cyclic_power_mem hh hm' hg⟩
  obtain ⟨i,s,hs,he⟩ := hc g hg
  have hs' : s ∈ CommAxis a := by
    rw [show s = (a^i)⁻¹ * g by rw [he, inv_mul_cancel_left]]
    exact (CommAxis a).mul_mem ((CommAxis a).inv_mem ((CommAxis a).zpow_mem ha i)) hg
  rw [he]
  exact (((Commute.refl a).pow_left m).zpow_right i).mul_right (hcomm s hs hs')

end K2148
