import Poizat.ResidualCompact

open Set Filter
open scoped Pointwise

namespace Poizat.Residual

variable {G : Type*} [Group G]

/-- A finite transversal for a finite-index subgroup. -/
theorem finite_reps (H : Subgroup G) [H.FiniteIndex] :
    ∃ T : Set G, T.Finite ∧ ∀ x : G, ∃ y ∈ T, y⁻¹ * x ∈ H := by
  let _ : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let out : G ⧸ H → G := Quotient.out
  refine ⟨range out, finite_range out, fun x => ⟨out x, mem_range_self _, ?_⟩⟩
  exact QuotientGroup.eq.mp (QuotientGroup.out_eq' (x : G ⧸ H))

/-- Include representatives of the next finite quotient and the next
enumerated element by multiplying the previous representatives by
corrections in the current subgroup. -/
theorem generators_of_chain [Countable G] {N : ℕ → FiniteIndexNormalSubgroup G}
    (hN : StrictAnti N) :
    ∃ S : Set G, S.Infinite ∧ Subgroup.closure S = ⊤ ∧
      ∀ k, (S \ (N k : Set G)).Finite := by
  classical
  obtain ⟨g, hg⟩ := exists_surjective_nat G
  choose T hT hrep using fun i => finite_reps (N i).toSubgroup
  choose t ht ht' using fun i => IsConcreteLE.exists_of_lt (hN (Nat.lt_succ_self i))
  let U : ℕ → Set G := fun i => insert (g i) (T i)
  have hU (i : ℕ) : (U i).Finite := (hT i).insert _
  let B : ℕ → Set G := fun i =>
    insert (t i) ((U i)⁻¹ * U (i + 1) ∩ (N i : Set G))
  have hB (i : ℕ) : (B i).Finite :=
    (((hU i).inv.mul (hU (i + 1))).inter_of_left _).insert _
  have hBN (i : ℕ) : B i ⊆ (N i : Set G) := by
    rintro x (rfl | hx)
    · exact ht i
    · exact hx.2
  let S := U 0 ∪ ⋃ i, B i
  refine ⟨S, ?_, ?_, ?_⟩
  · have hne (i j : ℕ) (hij : i < j) : t i ≠ t j :=
      fun heq => ht' i (by rw [heq]; exact hN.antitone hij (ht j))
    have hinj : Function.Injective t := by
      intro i j heq
      rcases lt_trichotomy i j with hij | hij | hij
      · exact (hne i j hij heq).elim
      · exact hij
      · exact (hne j i hij heq.symm).elim
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨i, rfl⟩
    exact Or.inr (mem_iUnion.mpr ⟨i, mem_insert _ _⟩)
  · have hgen (i : ℕ) : U i ⊆ (Subgroup.closure S : Set G) := by
      induction i with
      | zero => exact fun _ hx => Subgroup.subset_closure (Or.inl hx)
      | succ i ih =>
        intro x hx
        obtain ⟨y, hy, hxy⟩ := hrep i x
        have hyy : y ∈ U i := Or.inr hy
        have hz : y⁻¹ * x ∈ B i :=
          Or.inr ⟨Set.mul_mem_mul (Set.mem_inv.mpr (by simpa using hyy)) hx, hxy⟩
        have hzs : y⁻¹ * x ∈ S := Or.inr (mem_iUnion.mpr ⟨i, hz⟩)
        have hxm := (Subgroup.closure S).mul_mem (ih hyy) (Subgroup.subset_closure hzs)
        simpa using hxm
    apply (Subgroup.closure S).eq_top_iff'.mpr
    intro x
    obtain ⟨i, rfl⟩ := hg x
    exact hgen i (mem_insert _ _)
  · intro k
    have hf : (⋃ i ∈ Finset.range k, B i).Finite :=
      (Finset.range k).finite_toSet.biUnion (fun i _ => hB i)
    refine ((hU 0).union hf).subset ?_
    rintro x ⟨hx | hx, hn⟩
    · exact Or.inl hx
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hik : i < k := lt_of_not_ge fun hki => hn (hN.antitone hki (hBN i hi))
      exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hik, hi⟩)

theorem no_chain [Countable G] (h : Fast G) (N : ℕ → FiniteIndexNormalSubgroup G)
    (hN : StrictAnti N) : False := by
  obtain ⟨S, hinf, hgen, hS⟩ := generators_of_chain hN
  obtain ⟨n, hn⟩ := h S hinf hgen
  obtain ⟨f, hf⟩ := exists_no_limit hN
  let A : Set G := insert 1 (S ∪ S⁻¹)
  have hA (k : ℕ) : (A \ (N k : Set G)).Finite := by
    refine (((hS k).union (hS k).inv).insert 1).subset ?_
    rintro x ⟨rfl | hx | hx, hn'⟩
    · exact mem_insert _ _
    · exact Or.inr (Or.inl ⟨hx, hn'⟩)
    · refine Or.inr (Or.inr (Set.mem_inv.mpr ⟨Set.mem_inv.mp hx, ?_⟩))
      intro hinv
      exact hn' (by rw [← inv_inv x]; exact (N k).toSubgroup.inv_mem hinv)
  exact hf (limit_of_pow hA n f fun i => hn.ge (mem_univ (f i)))

/-- A minimal finite-index normal subgroup lies in every finite-index
subgroup, by intersecting with its normal core. -/
theorem finite_test_set [Countable G] (h : Fast G) :
    ∃ F : Set G, F.Finite ∧
      ∀ H : Subgroup G, F ⊆ H → H.FiniteIndex → H = ⊤ := by
  classical
  have hmin : ∃ M : FiniteIndexNormalSubgroup G, ∀ K : FiniteIndexNormalSubgroup G,
      ¬ K < M := by
    by_contra! hnone
    choose smaller hsmaller using hnone
    let N : ℕ → FiniteIndexNormalSubgroup G :=
      Nat.rec (FiniteIndexNormalSubgroup.ofSubgroup ⊤) (fun _ => smaller)
    exact no_chain h N (strictAnti_nat_of_succ_lt fun i => hsmaller (N i))
  obtain ⟨M, hM⟩ := hmin
  obtain ⟨F, hF, hrep⟩ := finite_reps M.toSubgroup
  refine ⟨F, hF, fun H hFH hH => ?_⟩
  let K := FiniteIndexNormalSubgroup.ofSubgroup H.normalCore
  have hle : M ≤ K := by
    have he : M ⊓ K = M :=
      eq_of_le_of_not_lt inf_le_left (hM _)
    exact le_trans he.ge inf_le_right
  apply H.eq_top_iff'.mpr
  intro x
  obtain ⟨y, hy, hyx⟩ := hrep x
  simpa using H.mul_mem (hFH hy) (H.normalCore_le (hle hyx))

end Poizat.Residual
