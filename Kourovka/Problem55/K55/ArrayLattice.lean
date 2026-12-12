import K55.ArrayData

/-! Restriction and projection of a finite spanning module. -/

namespace K55.ArrayData
variable {K : Type} [Field K] {R : Subring K}
  {V : Type} [AddCommGroup V] [Module K V]

private lemma clear_scalar [IsFractionRing R K] (M : Submodule R V) {x : V}
    (hx : x ∈ Submodule.span K (M : Set V)) : ∃ a : R, a ≠ 0 ∧ (a:K) • x ∈ M := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨a,ha,he⟩ := ihx
    obtain ⟨b,hb,hf⟩ := ihy
    refine ⟨a*b, mul_ne_zero ha hb, ?_⟩
    rw [Subring.coe_mul, smul_add]
    apply M.add_mem
    · rw [mul_comm, mul_smul]
      exact M.smul_mem b he
    · rw [mul_smul]
      exact M.smul_mem a hf
  | smul r x _ ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,c,hc,hr⟩ := IsFractionRing.div_surjective R r
    have hc' : c ≠ 0 := nonZeroDivisors.ne_zero hc
    have hck : (c:K) ≠ 0 := fun e => hc' (Subtype.ext e)
    change (b:K) / (c:K) = r at hr
    refine ⟨c*a,mul_ne_zero hc' ha,?_⟩
    rw [← hr, Subring.coe_mul, smul_smul,
      show (c:K)*a*(b/c:K) = b*a by field_simp, mul_smul]
    exact M.smul_mem b he

def subLattice (M : Submodule R V) (U : Submodule K V) : Submodule R U :=
  M.comap (U.subtype.restrictScalars R)

theorem subLattice_fg [IsNoetherianRing R] {M : Submodule R V} (hM : M.FG) (U : Submodule K V) :
    (subLattice M U).FG := by
  apply Submodule.fg_of_fg_map_injective (U.subtype.restrictScalars R) Subtype.val_injective
  exact hM.of_le (Submodule.map_comap_le _ _)

theorem subLattice_span [IsFractionRing R K] {M : Submodule R V}
    (hM : Submodule.span K (M : Set V) = ⊤) (U : Submodule K V) :
    Submodule.span K (subLattice M U : Set U) = ⊤ := by
  apply top_unique
  intro x _
  have hx : x.val ∈ Submodule.span K (M : Set V) := by rw [hM]; exact Submodule.mem_top
  obtain ⟨a,ha,h⟩ := clear_scalar M hx
  have h' : (a:K) • x ∈ Submodule.span K (subLattice M U : Set U) :=
    Submodule.subset_span (show (a:K) • x ∈ subLattice M U from h)
  have ha' : (a:K) ≠ 0 := fun e => ha (Subtype.ext e)
  have h'' := (Submodule.span K (subLattice M U : Set U)).smul_mem (a:K)⁻¹ h'
  rwa [inv_smul_smul₀ ha'] at h''

def quotLattice (M : Submodule R V) (U : Submodule K V) : Submodule R (V ⧸ U) :=
  M.map (U.mkQ.restrictScalars R)

theorem quotLattice_fg {M : Submodule R V} (hM : M.FG) (U : Submodule K V) :
    (quotLattice M U).FG := hM.map _

theorem quotLattice_span {M : Submodule R V}
    (hM : Submodule.span K (M : Set V) = ⊤) (U : Submodule K V) :
    Submodule.span K (quotLattice M U : Set (V ⧸ U)) = ⊤ := by
  change Submodule.span K (U.mkQ '' (M : Set V)) = ⊤
  rw [← Submodule.map_span, hM, Submodule.map_top, LinearMap.range_eq_top]
  exact U.mkQ_surjective

end K55.ArrayData
