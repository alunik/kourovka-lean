import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Int.Interval

/-! Finite cyclic covers and powers of cyclic subgroups. -/
namespace K2148

variable {G : Type} [Group G]

theorem cyclic_cover_index {H : Subgroup G} {a : G} (ha : a ∈ H)
    (hf : ∃ S : Set G, S.Finite ∧ ∀ g ∈ H, ∃ i : ℤ, ∃ s ∈ S, g = a^i * s) :
    (Subgroup.zpowers (⟨a,ha⟩ : H)).FiniteIndex := by
  obtain ⟨S, hS, hc⟩ := hf
  let A : H := ⟨a, ha⟩
  let K := Subgroup.zpowers A
  have hS' : Set.Finite {s : H | (s : G) ∈ S} :=
    hS.preimage (f := fun s : H => (s : G)) Subtype.val_injective.injOn
  let F : H → H ⧸ K := fun s => QuotientGroup.mk s⁻¹
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply Set.finite_univ_iff.mp
  apply (hS'.image F).subset
  intro q _
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨i, s, hs, e⟩ := hc (v : G)⁻¹ (H.inv_mem v.property)
  have hsH : s ∈ H := by
    rw [show s = (a^i)⁻¹ * (v : G)⁻¹ by rw [e, inv_mul_cancel_left]]
    exact H.mul_mem (H.inv_mem (H.zpow_mem ha i)) (H.inv_mem v.property)
  let t : H := ⟨s, hsH⟩
  have he : v⁻¹ = A^i * t := Subtype.ext (by simpa [A, t] using e)
  refine ⟨t, hs, QuotientGroup.eq.mpr ?_⟩
  show (t⁻¹)⁻¹ * v ∈ K
  rw [show v = (A^i*t)⁻¹ by rw [← he, inv_inv], inv_inv, mul_inv_rev, mul_inv_cancel_left]
  exact K.inv_mem (Subgroup.zpow_mem_zpowers A i)

theorem cyclic_power_mem {H : Subgroup G} {a g : G} (ha : a ∈ H)
    (hf : (Subgroup.zpowers (⟨a, ha⟩ : H)).FiniteIndex) (hg : g ∈ H) :
    ∃ k : ℕ, 0 < k ∧ ∃ j : ℤ, g^k = a^j := by
  obtain ⟨k, hk, _, he⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero hf.index_ne_zero (⟨g, hg⟩ : H)
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp he
  refine ⟨k, hk, j, ?_⟩
  simpa using congrArg H.subtype hj.symm

private theorem power_reps {x : G} (hi : (Subgroup.zpowers x).FiniteIndex)
    {n : ℕ} (hn : 0 < n) :
    ∃ S : Set G, S.Finite ∧ ∀ g : G, ∃ i : ℤ, ∃ s ∈ S, g = s * (x^n)^i := by
  let K := Subgroup.zpowers x
  have : Finite (G ⧸ K) := Subgroup.finiteIndex_iff_finite_quotient.mp hi
  let F : (G ⧸ K) × Set.Ico (0 : ℤ) (n : ℤ) → G := fun t => t.1.out * x ^ t.2.val
  refine ⟨Set.range F, Set.finite_range F, fun g => ?_⟩
  let q : G ⧸ K := QuotientGroup.mk g
  have h : q.out⁻¹ * g ∈ K := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp h
  have hn' : (0 : ℤ) < n := by omega
  have hr : j % (n : ℤ) ∈ Set.Ico (0 : ℤ) (n : ℤ) :=
    ⟨Int.emod_nonneg j hn'.ne', Int.emod_lt_of_pos j hn'⟩
  refine ⟨j / (n : ℤ), q.out * x^(j % (n : ℤ)), ⟨(q, ⟨_,hr⟩), rfl⟩, ?_⟩
  calc
    g = q.out * x ^ j := by rw [hj, mul_inv_cancel_left]
    _ = q.out * x ^ (j % (n : ℤ) + (n : ℤ) * (j / (n : ℤ))) := by rw [Int.emod_add_mul_ediv]
    _ = _ := by rw [zpow_add, zpow_mul, zpow_natCast, mul_assoc]

theorem cyclic_index_pow {x : G} (hi : (Subgroup.zpowers x).FiniteIndex)
    {n : ℕ} (hn : 0 < n) : (Subgroup.zpowers (x^n)).FiniteIndex := by
  obtain ⟨S,hS,h⟩ := power_reps hi hn
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply Set.finite_univ_iff.mp
  apply (hS.image (QuotientGroup.mk (s := Subgroup.zpowers (x ^ n)))).subset
  intro q _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨i,s,hs,rfl⟩ := h g
  refine ⟨s, hs, QuotientGroup.eq.mpr ?_⟩
  rw [inv_mul_cancel_left]
  exact Subgroup.zpow_mem_zpowers _ _

theorem finite_image {Q : Type} [Group Q] (p : G →* Q) {H : Subgroup G} {h : G} (hh : h ∈ H)
    (hi : (Subgroup.zpowers (⟨h,hh⟩ : H)).FiniteIndex) {n : ℕ} (hn : 0 < n)
    (he : p (h^n) = 1) : Set.Finite (p '' (H : Set G)) := by
  obtain ⟨S,hS,hc⟩ := power_reps hi hn
  let P := p.comp H.subtype
  have he' : P ((⟨h,hh⟩ : H)^n) = 1 := by simpa [P] using he
  apply (hS.image P).subset
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨j,s,hs,hg'⟩ := hc ⟨g,hg⟩
  refine ⟨s, hs, ?_⟩
  change P s = P ⟨g,hg⟩
  rw [hg', map_mul, map_zpow, he', one_zpow, mul_one]

end K2148
