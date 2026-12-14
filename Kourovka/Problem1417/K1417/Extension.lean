import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Commutator.Basic

/-! Integer coordinates in a group extension, independent of the presentation. -/

namespace K1417

open scoped commutatorElement IsMulCommutative

/-- Commuting lifts of the coordinate vectors modulo `N` leave no additional kernel. -/
theorem kernel_step {P G : Type} [Group P] [Group G] (p : P →* G)
    (ψ : ℕ → G →* Multiplicative ℤ) (T : ℕ → P) (N : Subgroup P) [N.Normal]
    (hN : ∀ a ∈ N, p a = 1 → a = 1) (hzero : ∀ a ∈ N, ∀ j, ψ j (p a) = 1)
    (hunit : ∀ i j, ψ i (p (T j)) = if i = j then Multiplicative.ofAdd 1 else 1)
    (hcomm : ∀ i j, ⁅T i, T j⁆ ∈ N)
    (hgen : Subgroup.closure ((N : Set P) ∪ Set.range T) = ⊤) : Function.Injective p := by
  let q := QuotientGroup.mk' N
  let A := Subgroup.closure (Set.range fun j => q (T j))
  have : IsMulCommutative A := by
    apply Subgroup.isMulCommutative_closure
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hcomm i j)
  let t : ℕ → A := fun j => ⟨q (T j), Subgroup.subset_closure ⟨j, rfl⟩⟩
  -- A finite set of indices suffices, and any larger set gives the same expression.
  have collect (a : P) : ∃ u : Finset ℕ, ∀ v : Finset ℕ, u ⊆ v →
      q a = ((∏ i ∈ v, t i ^ (ψ i (p a)).toAdd : A) : P ⧸ N) := by
    have ha : a ∈ Subgroup.closure ((N : Set P) ∪ Set.range T) := by
      rw [hgen]
      exact Subgroup.mem_top _
    induction ha using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨j, rfl⟩
      · refine ⟨∅, fun v _ => ?_⟩
        have hx' : q x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
        simp [hx', hzero x hx]
      · refine ⟨{j}, fun v hv => ?_⟩
        rw [Finset.prod_eq_single_of_mem j (hv (Finset.mem_singleton_self j))]
        · simp [hunit, t]
        · intro i _ hij
          simp [hunit, hij]
    | one => exact ⟨∅, fun v _ => by simp⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨u, hu⟩ := ihx
      obtain ⟨w, hw⟩ := ihy
      refine ⟨u ∪ w, fun v hv => ?_⟩
      rw [map_mul q, hu v (Finset.subset_union_left.trans hv),
        hw v (Finset.subset_union_right.trans hv)]
      simp only [map_mul, toAdd_mul, zpow_add, Finset.prod_mul_distrib,
        Subgroup.coe_mul]
    | inv x _ ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨u, fun v hv => ?_⟩
      rw [map_inv q, hu v hv]
      simp only [map_inv, toAdd_inv, zpow_neg, Finset.prod_inv_distrib,
        Subgroup.coe_inv]
  apply (injective_iff_map_eq_one p).mpr
  intro a ha
  obtain ⟨u, hu⟩ := collect a
  apply hN a _ ha
  apply (QuotientGroup.eq_one_iff a).mp
  change q a = 1
  rw [hu u (by rfl)]
  simp [ha]

/-- A subgroup containing the common kernel and all unit lifts is the whole group when
the coordinates of each element have finite support. -/
theorem spans {G : Type} [Group G] (ψ : ℕ → G →* Multiplicative ℤ) (s : ℕ → G)
    (hfin : ∀ g, Set.Finite {i | ψ i g ≠ 1})
    (hunit : ∀ i j, ψ i (s j) = if i = j then Multiplicative.ofAdd 1 else 1)
    (U : Subgroup G) (hk : ∀ g, (∀ i, ψ i g = 1) → g ∈ U) (hs : ∀ j, s j ∈ U) :
    U = ⊤ := by
  have cancel (S : Set ℕ) (hS : S.Finite) :
      ∀ x, (∀ i ∉ S, ψ i x = 1) → x ∈ U := by
    induction S, hS using Set.Finite.induction_on with
    | empty => exact fun x hx => hk x fun i => hx i (Set.notMem_empty i)
    | @insert j S _ _ ih =>
      intro x hx
      let b := s j ^ (ψ j x).toAdd
      have hb : b ∈ U := U.zpow_mem (hs j) _
      have hx' : x / b ∈ U := by
        apply ih
        intro i hi
        dsimp only [b]
        rw [map_div, div_eq_one, map_zpow, hunit]
        by_cases hij : i = j
        · subst i
          rw [ite_eq_left rfl, ← Int.ofAdd_mul, Int.one_mul]
          rfl
        · rw [ite_eq_right hij, one_zpow]
          exact hx i (by simp [hij, hi])
      simpa using U.mul_mem hx' hb
  apply top_unique
  intro x _
  apply cancel _ (hfin x) x
  intro i hi
  exact not_ne_iff.mp hi

end K1417
