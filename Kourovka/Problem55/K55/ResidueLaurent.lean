import K55.ResidueStable
import K55.ResidueUnit
import K55.SlopeSmall

/-! Construction of both places for a triangular Laurent extension. -/

noncomputable section
set_option autoImplicit false
namespace K55.Residue
variable {K : Type} [Field K] {E : Subfield K} {R : Subring K} {t : K}
  {α β : K ≃+* K} {σ τ : E ≃+* E}

/-- At the last transcendental variable of a triangular tower, all the hypotheses
of the two-place argument and residue descent hold simultaneously. -/
theorem places [IsNoetherianRing R] (inc : R ≤ E.toSubring)
    (frac : ∀ x ∈ E, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a/b)
    (ht : Transcendental E t) (gen : Subfield.closure ((E : Set K) ∪ {t}) = ⊤)
    (resP : ∀ x : E, α (x:K) = (σ x:K)) (resQ : ∀ x : E, β (x:K) = (τ x:K))
    (comm : ∀ x, α (β x) = β (α x))
    (facP : ∃ a ∈ R, a⁻¹ ∈ R ∧ α t = a * t)
    (facQ : ∃ b ∈ R, b⁻¹ ∈ R ∧ β t = b * t) : Nonempty (Places E R t α β σ τ) := by
  have hti : Transcendental E t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  have geni : Subfield.closure ((E : Set K) ∪ {t⁻¹}) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply Subfield.closure_le.mpr
    rintro a (ha | ha)
    · exact Subfield.subset_closure (Or.inl ha)
    · have hm : t⁻¹ ∈ Subfield.closure ((E : Set K) ∪ {t⁻¹}) :=
        Subfield.subset_closure (Or.inr rfl)
      have ea : a = t := ha
      rw [ea]
      change t ∈ Subfield.closure ((E : Set K) ∪ {t⁻¹})
      simpa only [inv_inv] using (Subfield.closure ((E : Set K) ∪ {t⁻¹})).inv_mem hm
  obtain ⟨w,hθ,hw,hwE,hv⟩ := exists_small_place E t ht gen
  obtain ⟨u,hθ',hu,huE,_⟩ := exists_small_place E t⁻¹ hti geni
  have hw' : w.v t < 1 := hw.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr zero_lt_one))
  have he : w.v t = (u.v t)⁻¹ := by rw [hw, ← hu, map_inv₀]
  have hu' : 1 < u.v t := by
    rw [he, inv_lt_one₀ (u.v.pos_iff.mpr ht.ne_zero)] at hw'
    exact hw'
  have htw : w.v t * u.v t = 1 := by
    rw [he, inv_mul_cancel₀ (u.v.pos_iff.mpr ht.ne_zero).ne']
  have hwR : ∀ a ∈ R, a ≠ 0 → w.v a = 1 := fun a h => hwE a (inc h)
  have huR : ∀ a ∈ R, a ≠ 0 → u.v a = 1 := fun a h => huE a (inc h)
  refine ⟨{
    w := w
    u := u
    hθ := hθ'.trans hθ.symm
    hv := hv
    hu := laurent_product hwR huR hw' hu' htw ht.ne_zero
    hwq := fun x h => hwE x x.property (fun heq => h (Subtype.ext heq))
    huq := fun x h => huE x x.property (fun heq => h (Subtype.ext heq))
    hα := stable_place inc frac gen hwE hw'.ne ht.ne_zero resP facP
    hβ := stable_place inc frac gen hwE hw'.ne ht.ne_zero resQ facQ
    hα' := stable_place inc frac gen huE hu'.ne' ht.ne_zero resP facP
    hβ' := stable_place inc frac gen huE hu'.ne' ht.ne_zero resQ facQ
    noeth := Laurent.noetherian_closure R (Set.finite_singleton t)
    frac := poly_fractionRing gen frac
    inc := poly_inc R t
    t_pos := w.v.pos_iff.mpr ht.ne_zero
    t_lt := hw'
    integral := poly_small hwR hw'
    divide := poly_divide inc hwR hw'
    clear := clear_laurent ht.ne_zero
    split := split_poly inc
    lower := lower_unit inc hwR huR hw' hu' ht.ne_zero
    restrictP := resP
    restrictQ := resQ
    commute := comm
    factorP := ?_
    factorQ := ?_
  }⟩
  · obtain ⟨a,ha,hb,e⟩ := facP
    exact ⟨⟨a,inc ha⟩,ha,hb,e⟩
  · obtain ⟨a,ha,hb,e⟩ := facQ
    exact ⟨⟨a,inc ha⟩,ha,hb,e⟩

end K55.Residue
