import K1234.Statement

noncomputable section
namespace Kazarin
open Module Representation
open scoped Classical commutatorElement

variable {G V : Type} [Group G] [Fintype G] [AddCommGroup V]
  [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]

omit [Fintype G] in
private lemma scalar_trace (T : Module.End ℂ V) (h : ∀ g, T * ρ g = ρ g * T) :
    T = ((LinearMap.trace ℂ V T) / (finrank ℂ V : ℂ)) • (1 : Module.End ℂ V) := by
  let U : ρ.IntertwiningMap ρ := ⟨T, h⟩
  obtain ⟨c, hc⟩ :=
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 U
  rw [IntertwiningMap.algebraMap_apply] at hc
  have hc' : T = c • (1 : Module.End ℂ V) := congrArg IntertwiningMap.toLinearMap hc.symm
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) _
  have : Nontrivial V := ρ.asModuleEquiv.injective.nontrivial
  have hd : (finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℂ) (M := V)).ne'
  have ht : LinearMap.trace ℂ V 1 = (finrank ℂ V : ℂ) := LinearMap.trace_id _ _
  rw [hc', map_smul, ht, smul_eq_mul, mul_div_cancel_right₀ _ hd]

omit [Fintype G] in
private lemma trace_sum_mul {ι : Type} [Fintype ι] (z : ι → G) (y : G)
    (h : ∀ g, (∑ i, ρ (z i)) * ρ g = ρ g * (∑ i, ρ (z i))) :
    ∑ i, ρ.character (z i * y) =
      ((∑ i, ρ.character (z i)) / (finrank ℂ V : ℂ)) * ρ.character y := by
  simp only [Representation.character, map_mul, ← map_sum, ← Finset.sum_mul]
  conv_lhs => rw [scalar_trace ρ _ h, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]

private lemma conjugate_sum (x y : G) :
    ∑ a : G, ρ.character (a*x*a⁻¹ * y) =
      ((Fintype.card G : ℂ) * ρ.character x / (finrank ℂ V : ℂ)) * ρ.character y := by
  rw [trace_sum_mul ρ (fun a => a*x*a⁻¹) y]
  · simp [ρ.char_conj]
  intro g
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ ?_
  intro a
  simp only [Equiv.coe_mulLeft, ← map_mul]
  congr 1
  group

private lemma comm_trace :
    ∑ p : G × G, ρ.character ⁅p.1,p.2⁆ =
      (Fintype.card G : ℂ)^2 / (finrank ℂ V : ℂ) := by
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
    exact_mod_cast (Nat.card_pos (α := G)).ne')
  have ho := ρ.char_orthonormal ρ
  rw [ite_eq_left ⟨Representation.Equiv.refl ρ⟩, Nat.card_eq_fintype_card] at ho
  have hn : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
  have h := congrArg (fun z => (Fintype.card G : ℂ) * z) ho
  simp only [mul_inv_cancel_left₀ hn, mul_one] at h
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [commutatorElement_def, conjugate_sum]
  simp_rw [div_mul_eq_mul_div, mul_assoc]
  rw [← Finset.sum_div, ← Finset.mul_sum, h, sq]

lemma comm_translate (y : G) :
    ∑ p : G × G, ρ.character (⁅p.1,p.2⁆ * y) =
      ((Fintype.card G : ℂ)^2 / (finrank ℂ V : ℂ)^2) * ρ.character y := by
  rw [trace_sum_mul ρ (fun p : G × G => ⁅p.1,p.2⁆) y]
  · rw [comm_trace, div_div, sq (finrank ℂ V : ℂ)]
  intro g
  rw [Finset.sum_mul, Finset.mul_sum]
  let e : Equiv.Perm G := (MulAut.conj g⁻¹).toEquiv
  refine Fintype.sum_equiv (Equiv.prodCongr e e) _ _ ?_
  rintro ⟨x,z⟩
  have he (a : G) : e a = g⁻¹ * a * (g⁻¹)⁻¹ := rfl
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, he,
    commutatorElement_def, ← map_mul]
  congr 1
  group

lemma surface_trace (n : ℕ) :
    ∑ t : Fin n → G × G, ρ.character (word n t) =
      ((Fintype.card G : ℂ)^2 / (finrank ℂ V : ℂ)^2)^n * (finrank ℂ V : ℂ) := by
  induction n with
  | zero => simp [word, ρ.char_one]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => G × G))
        (fun t => ρ.character (word (n+1) t)), Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fin.consEquiv_apply, word, Fin.cons_zero, Fin.tail_cons, comm_translate]
    rw [← Finset.mul_sum, ih, pow_succ' _ n, mul_assoc]

lemma irr_surface (χ : Irr G) (n : ℕ) :
    ∑ t : Fin n → G × G, χ.val (word n t) =
      ((Fintype.card G : ℂ)^2 / (deg χ : ℂ)^2)^n * (deg χ : ℂ) := by
  rcases χ with ⟨f,V,hV,mV,dV,ρ,hρ,rfl⟩
  simpa [deg, Representation.char_one] using surface_trace ρ n

end Kazarin
