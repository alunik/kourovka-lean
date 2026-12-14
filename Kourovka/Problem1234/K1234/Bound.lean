import K1234.Statement

/-! The degree of an irreducible representation is at most the index of an
abelian kernel. The joint eigenspace and invariant-span arguments adapt those
in K1951/RepEigen and K1951/Orbit to this quotient map. -/

noncomputable section
namespace Kazarin
open Module
open scoped MonoidAlgebra

private theorem joint_eigen_finset {ι W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] [Nontrivial W] (s : Finset ι) (a : ι → End ℂ W)
    (hc : ∀ i j, a i * a j = a j * a i) :
    ∃ v : W, v ≠ 0 ∧ ∀ i ∈ s, ∃ z : ℂ, a i v = z • v := by
  classical
  induction s using Finset.induction_on generalizing W with
  | empty =>
    obtain ⟨v, hv⟩ := exists_ne (0 : W)
    exact ⟨v, hv, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨z, hz⟩ := (a i).exists_eigenvalue
    let E := (a i).eigenspace z
    obtain ⟨u, hu⟩ := hz.exists_hasEigenvector
    have : Nontrivial E := ⟨⟨⟨u, hu.1⟩, 0, fun h => hu.2 (congrArg Subtype.val h)⟩⟩
    have hs (j : ι) : ∀ x ∈ E, a j x ∈ E := by
      intro x hx
      apply End.mem_eigenspace_iff.mpr
      rw [← End.mul_apply, hc i j, End.mul_apply, End.mem_eigenspace_iff.mp hx, map_smul]
    let b : ι → End ℂ E := fun j => (a j).restrict (hs j)
    have hb (j k) : b j * b k = b k * b j := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun (m : End ℂ W) => m x.val) (hc j k)
    obtain ⟨v, hv, hv'⟩ := ih b hb
    refine ⟨v.val, fun h => hv (Subtype.ext h), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨z, End.mem_eigenspace_iff.mp v.property⟩
    obtain ⟨t, ht⟩ := hv' j hj
    exact ⟨t, congrArg Subtype.val ht⟩

variable {G Q : Type} [Group G] [Group Q] [Fintype G] [Fintype Q]

/-- An arbitrary section gives enough translates of one kernel eigenvector to
span the representation. No splitting of the extension is needed. -/
theorem degree_bounds (π : G →* Q) [IsMulCommutative π.ker]
    (s : Q → G) (hs : Function.RightInverse s π) (χ : Irr G) :
    1 ≤ deg χ ∧ deg χ ≤ Fintype.card Q := by
  classical
  obtain ⟨V, _, _, _, ρ, hρ, eq⟩ := χ.property
  have : Nontrivial V := IsSimpleModule.nontrivial ℂ[G] ρ.asModule
  have hdeg : deg χ = finrank ℂ V := by simp [deg, ← eq]
  rw [hdeg]
  refine ⟨finrank_pos, ?_⟩
  have hc (i j : π.ker) : ρ (i : G) * ρ (j : G) = ρ (j : G) * ρ (i : G) := by
    rw [← map_mul, ← map_mul, setLike_mul_comm i.property j.property]
  obtain ⟨v, hv, heig⟩ := joint_eigen_finset Finset.univ (fun i : π.ker => ρ (i : G)) hc
  let L := Submodule.span ℂ (Set.range fun x => ρ (s x) v)
  have orbit (g : G) : ρ g v ∈ L := by
    have hx : (s (π g))⁻¹ * g ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hs (π g), inv_mul_cancel]
    obtain ⟨a, ha⟩ := heig ⟨_, hx⟩ (Finset.mem_univ _)
    change ρ ((s (π g))⁻¹ * g) v = a • v at ha
    have ev : ρ g v = a • ρ (s (π g)) v := by
      rw [← map_smul, ← ha, ← End.mul_apply, ← map_mul, mul_inv_cancel_left]
    rw [ev]
    exact L.smul_mem a (Submodule.subset_span (Set.mem_range_self (π g)))
  have hL (g : G) : L ≤ L.comap (ρ g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    change ρ g (ρ (s x) v) ∈ L
    rw [← End.mul_apply, ← map_mul]
    exact orbit _
  let S : Subrepresentation ρ := ⟨L, fun g _ hx => hL g hx⟩
  have hsne : S ≠ ⊥ := by
    intro he
    have hm : v ∈ S.toSubmodule := by simpa using orbit 1
    rw [he] at hm
    exact hv hm
  have htop : L = ⊤ :=
    congrArg Subrepresentation.toSubmodule ((hρ.eq_bot_or_eq_top S).resolve_left hsne)
  have hcard : finrank ℂ L ≤ Fintype.card Q :=
    finrank_range_le_card (R := ℂ) (fun x => ρ (s x) v)
  rw [← finrank_top ℂ V, ← htop]
  exact hcard

end Kazarin
