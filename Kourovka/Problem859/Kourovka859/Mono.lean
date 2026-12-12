import Kourovka859.Basic

open Set Topology
namespace Protasov

variable {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

/-- If both the generator and its square generate dense cyclic subgroups
(allowing the square to be trivial), then the forward orbit is already dense.
Reflecting even powers around exponent -1 avoids any countability assumptions. -/
private theorem forward_dense (x : Q)
    (hx : DenseRange (fun n : ℤ => x ^ n))
    (hxx : x ^ 2 ≠ 1 → DenseRange (fun n : ℤ => (x ^ 2) ^ n)) :
    DenseRange (fun n : ℕ => x ^ n) := by
  let P := (Submonoid.powers x).topologicalClosure
  have hc : IsClosed (P : Set Q) := (Submonoid.powers x).isClosed_topologicalClosure
  have hp : x ∈ P := (Submonoid.powers x).le_topologicalClosure (Submonoid.mem_powers x)
  have hi : x⁻¹ ∈ P := by
    by_cases ht : x ^ 2 = 1
    · rw [inv_eq_iff_mul_eq_one.mpr (show x * x = 1 by rwa [← pow_two])]
      exact hp
    let f : Q → Q := fun y => (y * x ^ 2)⁻¹
    have hf : Continuous f := by unfold f; fun_prop
    have hfix : f x⁻¹ = x⁻¹ := by simp [f, pow_two]
    have h : x⁻¹ ∈ (P : Set Q) ∪ f ⁻¹' (P : Set Q) := by
      refine (hxx ht).induction_on (p := fun y => y ∈ (P : Set Q) ∪ f ⁻¹' (P : Set Q))
        x⁻¹ (hc.union (hc.preimage hf)) ?_
      intro n
      cases n with
      | ofNat n =>
        left
        rw [Int.ofNat_eq_natCast, zpow_natCast]
        exact P.pow_mem (P.pow_mem hp 2) n
      | negSucc n =>
        right
        change (((x ^ 2) ^ Int.negSucc n) * x ^ 2)⁻¹ ∈ P
        rw [zpow_negSucc, pow_succ', mul_inv_rev, inv_inv, inv_mul_cancel_left]
        exact P.pow_mem (P.pow_mem hp 2) n
    exact h.elim id (fun h' => hfix ▸ (show f x⁻¹ ∈ P from h'))
  intro y
  change y ∈ P
  refine hx.induction_on (p := fun z => z ∈ P) y hc ?_
  intro n
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact P.pow_mem hp n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact P.pow_mem hi (n + 1)

/-- A dense forward orbit in a locally compact group forces compactness.
Bound the time from each nonnegative power to its next visit to a fixed
compact neighbourhood by a finite subcover. -/
private theorem compact_of_forward_dense [T2Space Q] [LocallyCompactSpace Q]
    (x : Q) (hx : DenseRange (fun n : ℕ => x ^ n)) : IsCompact (univ : Set Q) := by
  obtain ⟨K, hK, h1⟩ := exists_compact_mem_nhds (1 : Q)
  have hi : (1 : Q) ∈ interior K := mem_interior_iff_mem_nhds.mpr h1
  let U : ℕ → Set Q := fun j => (fun y : Q => x ^ (j + 1) * y) ⁻¹' interior K
  have ho : ∀ j, IsOpen (U j) := fun _ => isOpen_interior.preimage (by fun_prop)
  have hcov : K ⊆ ⋃ j, U j := by
    intro y _
    let W := (fun z : Q => z * (x * y)) ⁻¹' interior K
    have hW : IsOpen W := isOpen_interior.preimage (by fun_prop)
    have hw : (x * y)⁻¹ ∈ W := by
      change (x * y)⁻¹ * (x * y) ∈ interior K
      rwa [inv_mul_cancel]
    obtain ⟨j, hj⟩ := hx.exists_mem_open hW ⟨_, hw⟩
    refine mem_iUnion.mpr ⟨j, ?_⟩
    change x ^ (j + 1) * y ∈ interior K
    rw [pow_succ, mul_assoc]
    exact hj
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U ho hcov
  let b : ℕ := s.sup id
  have hnext : ∀ n : ℕ, ∃ i ≤ b, x ^ i * x ^ n ∈ K := by
    intro n
    induction n with
    | zero => exact ⟨0, Nat.zero_le _, by simpa using (interior_subset hi : (1 : Q) ∈ K)⟩
    | succ n ih =>
      obtain ⟨i, hle, hmem⟩ := ih
      have shift (a : ℕ) : x ^ a * x ^ (n+1) = x ^ (a+1) * x ^ n := by
        rw [pow_succ' x n, pow_succ x a, mul_assoc]
      cases i with
      | zero =>
        rw [pow_zero, one_mul] at hmem
        obtain ⟨j, hj, hy⟩ := mem_iUnion₂.mp (hs hmem)
        exact ⟨j, Finset.le_sup (f := id) hj, by rw [shift]; exact interior_subset hy⟩
      | succ a =>
        exact ⟨a, (Nat.le_succ a).trans hle, by rw [shift]; exact hmem⟩
  let B := ⋃ i ∈ Set.Iic b, (Homeomorph.mulLeft (x ^ i)) ⁻¹' K
  have hB : IsCompact B := (Set.finite_Iic b).isCompact_biUnion fun i _ =>
    (Homeomorph.mulLeft (x ^ i)).isCompact_preimage.mpr hK
  refine hB.of_isClosed_subset isClosed_univ ?_
  intro y _
  refine hx.induction_on (p := fun z => z ∈ B) y hB.isClosed ?_
  intro n
  obtain ⟨i, hle, hmem⟩ := hnext n
  exact mem_iUnion₂.mpr ⟨i, hle, hmem⟩

/-- In an abelian group the absence of nontrivial proper closed normal
subgroups forces every nonidentity element to generate a dense subgroup. -/
theorem abelian_compact [T2Space Q] [LocallyCompactSpace Q]
    (ab : ∀ x y : Q, x * y = y * x)
    (simpQ : ∀ H : Subgroup Q, H.Normal → IsClosed (H : Set Q) → H ≠ ⊤ → H = ⊥) :
    IsCompact (Set.univ : Set Q) := by
  rcases subsingleton_or_nontrivial Q with h | h
  · exact (Set.subsingleton_univ : (univ : Set Q).Subsingleton).isCompact
  obtain ⟨x, hx⟩ := exists_ne (1 : Q)
  have hd (z : Q) (hz : z ≠ 1) : DenseRange (fun n : ℤ => z ^ n) := by
    let H := (Subgroup.zpowers z).topologicalClosure
    have hn : H.Normal := by
      constructor
      intro a ha g
      rw [ab g a, mul_inv_cancel_right]
      exact ha
    have ht : H = ⊤ := by
      by_contra hne
      have he := simpQ H hn (Subgroup.zpowers z).isClosed_topologicalClosure hne
      have hm : z ∈ H := (Subgroup.zpowers z).le_topologicalClosure (Subgroup.mem_zpowers z)
      rw [he, Subgroup.mem_bot] at hm
      exact hz hm
    intro y
    change y ∈ H
    rw [ht]
    exact Subgroup.mem_top y
  exact compact_of_forward_dense x (forward_dense x (hd x hx) (hd (x ^ 2)))

end Protasov
