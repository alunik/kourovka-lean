import K1234.Statement
noncomputable section
namespace Kazarin
open scoped MonoidAlgebra Classical
variable {G : Type} [Group G] [Fintype G]

/-- Row orthogonality with the indexing by character functions used in the question. -/
theorem irr_orthogonal (χ ψ : Irr G) :
    ∑ g : G, χ.val g * ψ.val g⁻¹ =
      if χ = ψ then (Fintype.card G : ℂ) else 0 := by
  have hn : (Nat.card G : ℂ) ≠ 0 := NeZero.ne _
  let := invertibleOfNonzero hn
  by_cases h : χ = ψ
  · subst ψ
    rw [ite_eq_left rfl]
    obtain ⟨V, _, _, _, ρ, hρ, eq⟩ := χ.property
    rw [← eq, ← Nat.card_eq_fintype_card]
    have hself := Representation.char_orthonormal ρ ρ
    rw [ite_eq_left ⟨Representation.Equiv.refl ρ⟩] at hself
    simpa [mul_inv_cancel_left₀ hn] using congrArg ((Nat.card G : ℂ) * ·) hself
  rw [ite_eq_right h]
  obtain ⟨V, _, _, _, ρ, hρ, eq⟩ := χ.property
  obtain ⟨W, _, _, _, σ, hσ, ef⟩ := ψ.property
  have hne : ¬ Nonempty (σ.Equiv ρ) := by
    rintro ⟨e⟩
    apply h
    exact Subtype.ext (eq.symm.trans ((Representation.char_iso e).symm.trans ef))
  have hcross := Representation.char_orthonormal ρ σ
  rw [ite_eq_right hne, eq, ef] at hcross
  simpa [mul_inv_cancel_left₀ hn] using congrArg ((Nat.card G : ℂ) * ·) hcross

/-- Orthogonal nonzero rows in the finite dimensional space of functions are finite. -/
theorem irr_independent : LinearIndependent ℂ (fun χ : Irr G => χ.val) := by
  rw [linearIndependent_iff']
  intro s c hc ψ hψ
  have hzero (g : G) : ∑ χ ∈ s, c χ * χ.val g = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun hc g
  have hpair : ∑ χ ∈ s, c χ * (∑ g : G, χ.val g * ψ.val g⁻¹) = 0 := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hzero]
  simp_rw [irr_orthogonal] at hpair
  simpa [mul_ite, hψ, Fintype.card_ne_zero] using hpair

instance irrFintype : Fintype (Irr G) := by
  letI := irr_independent (G := G) |>.finite
  exact Fintype.ofFinite _

omit [Fintype G] in
theorem irr_one (χ : Irr G) : χ.val 1 = (deg χ : ℂ) := by
  obtain ⟨V, _, _, _, ρ, _, eq⟩ := χ.property
  simp [deg, ← eq]

omit [Fintype G] in
theorem irr_conj (χ : Irr G) (g h : G) :
    χ.val (h * g * h⁻¹) = χ.val g := by
  obtain ⟨V, _, _, _, ρ, _, eq⟩ := χ.property
  rw [← eq, ρ.char_conj]

/-- Maschke's theorem makes the family of irreducible representations separating. -/
private theorem separate (a : ℂ[G]) (ha : ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible],
    ρ.asAlgebraHom a = 0) : a = 0 := by
  have hsimple (M : Type) [AddCommGroup M] [Module ℂ[G] M] (hs : IsSimpleModule ℂ[G] M) :
      a ∈ Module.annihilator ℂ[G] M := by
    let _ := Module.restrictScalars ℂ ℂ[G] M
    let ρ : Representation ℂ G M := Representation.ofModule (k := ℂ) (G := G) M
    have hρ : ρ.IsIrreducible :=
      (Representation.isSimpleModule_iff_irreducible_ofModule M).mp hs
    have := ρ.asModuleEquiv.finiteDimensional
    apply Module.mem_annihilator.mpr
    intro v
    have hact : ρ.asAlgebraHom a v = a • v :=
      Representation.ofModule_asAlgebraHom_apply_apply (k := ℂ) (G := G) M a v
    rw [← hact, ha _ ρ, LinearMap.zero_apply]
  have htop : a ∈ (⊤ : Submodule ℂ[G] ℂ[G]).annihilator := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top, sSup_eq_iSup',
      Submodule.annihilator_iSup, Ideal.mem_iInf]
    intro m
    exact hsimple m.val m.property
  simpa using (Submodule.mem_annihilator.mp htop 1 Submodule.mem_top)

omit [Fintype G] in
/-- Schur's lemma in the trace-zero form used below. -/
private theorem central_zero {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (T : Module.End ℂ V) (hc : ∀ h, T * ρ h = ρ h * T)
    (ht : LinearMap.trace ℂ V T = 0) : T = 0 := by
  let f : ρ.IntertwiningMap ρ := ⟨T, hc⟩
  obtain ⟨z, hz⟩ :=
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 f
  have he : z • (1 : Module.End ℂ V) = T :=
    congrArg Representation.IntertwiningMap.toLinearMap hz
  have := IsSimpleModule.nontrivial ℂ[G] ρ.asModule
  have : Nontrivial V := ρ.asModuleEquiv.injective.nontrivial
  have hn : (Module.finrank ℂ V : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
  rw [← he, map_smul, LinearMap.trace_one, smul_eq_mul] at ht
  rw [← he, (mul_eq_zero.mp ht).resolve_right hn, zero_smul]

/-- A class function perpendicular to every irreducible character vanishes. -/
theorem class_eq_zero (c : G → ℂ) (hc : ∀ g h, c (h * g * h⁻¹) = c g)
    (ht : ∀ χ : Irr G, ∑ g : G, c g * χ.val g⁻¹ = 0) (g : G) : c g = 0 := by
  let a : ℂ[G] := ∑ x : G, c x • MonoidAlgebra.of ℂ G x⁻¹
  have ha : a = 0 := by
    apply separate
    intro V _ _ _ ρ hρ
    simp only [a, map_sum, map_smul, Representation.asAlgebraHom_of]
    apply central_zero ρ
    · intro h
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Fintype.sum_equiv (MulAut.conj h⁻¹).toEquiv _ _ fun x => ?_
      have he : (MulAut.conj h⁻¹).toEquiv x = h⁻¹ * x * (h⁻¹)⁻¹ := rfl
      simp only [smul_mul_assoc, mul_smul_comm, ← map_mul, he, hc]
      congr 2
      group
    · simpa only [map_sum, map_smul, smul_eq_mul, Representation.character] using
        ht ⟨ρ.character, V, inferInstance, inferInstance, inferInstance, ρ, hρ, rfl⟩
  have hz := congrArg (fun z : ℂ[G] => z.coeff g⁻¹) ha
  simpa [a, MonoidAlgebra.coeff_sum, Finset.sum_apply', MonoidAlgebra.of_apply,
    Finsupp.single_apply] using hz

/-- The character of the regular representation as a sum over actual irreducible
character functions, with their ordinary complex degrees as multiplicities. -/
theorem regular [DecidableEq G] (g : G) :
    ∑ χ : Irr G, (deg χ : ℂ) * χ.val g =
      if g = 1 then (Fintype.card G : ℂ) else 0 := by
  let c : G → ℂ := fun x => (∑ χ : Irr G, (deg χ : ℂ) * χ.val x) -
    (if x = 1 then (Fintype.card G : ℂ) else 0)
  apply sub_eq_zero.mp
  apply class_eq_zero c _ _ g
  · intro x h
    have hiff : h * x * h⁻¹ = 1 ↔ x = 1 := by
      rw [mul_inv_eq_one, mul_eq_left]
    simp only [c, irr_conj, hiff]
  · intro ψ
    simp only [c, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, irr_orthogonal]
    simp [mul_ite, ite_mul, irr_one, mul_comm]

end Kazarin
