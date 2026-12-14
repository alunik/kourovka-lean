import K516.Coproduct
import K516.Wreath

/-! Finite presentations for a semidirect product and for the three-coordinate step. -/

noncomputable section
namespace K516

variable {N G H : Type} [Group N] [Group G] [Group H]

private theorem fg_of_fp (G : Type) [Group G] [h : Group.IsFinitelyPresented G] :
    Group.FG G := by
  obtain ⟨n, f, hf, _⟩ := h.out
  exact Group.fg_of_surjective hf

/-- Checking the conjugation relation on generating sets suffices. We take monoid
    generators of the acting group so that only multiplication has to be checked. -/
private theorem equivariance (φ : G →* MulAut N) (a : N →* H) (b : G →* H)
    {S : Set N} {T : Set G} (hS : Subgroup.closure S = ⊤) (hT : Submonoid.closure T = ⊤)
    (h : ∀ n ∈ S, ∀ g ∈ T, a (φ g n) = MulAut.conj (b g) (a n)) :
    ∀ g, a.comp (φ g).toMonoidHom = (MulAut.conj (b g)).toMonoidHom.comp a := by
  intro g
  have hg : g ∈ Submonoid.closure T := by rw [hT]; trivial
  induction hg using Submonoid.closure_induction with
  | mem g hg =>
    apply MonoidHom.eq_of_eqOn_dense hS
    exact fun n hn => h n hn g hg
  | one =>
    apply MonoidHom.ext
    intro n
    simp
  | mul g k _ _ ihg ihk =>
    apply MonoidHom.ext
    intro n
    have e₁ : a (φ g (φ k n)) = MulAut.conj (b g) (a (φ k n)) :=
      DFunLike.congr_fun ihg (φ k n)
    have e₂ : a (φ k n) = MulAut.conj (b k) (a n) := DFunLike.congr_fun ihk n
    change a (φ (g * k) n) = MulAut.conj (b (g * k)) (a n)
    rw [map_mul, MulAut.mul_apply, e₁, e₂, map_mul, map_mul]
    rfl

/-- The conjugation relators present the semidirect product as a quotient of
    the free product. A map back from the semidirect product certifies the kernel. -/
theorem fp_semidirect [Group.IsFinitelyPresented N] [Group.IsFinitelyPresented G]
    (φ : G →* MulAut N) : Group.IsFinitelyPresented (SemidirectProduct N G φ) := by
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.mp (fg_of_fp N)
  obtain ⟨T, hT, hTf⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (fg_of_fp G))
  let f : CP N G →* SemidirectProduct N G φ :=
    CP.lift SemidirectProduct.inl SemidirectProduct.inr
  let r (p : N × G) : CP N G :=
    CP.left N G (φ p.2 p.1) / (CP.right N G p.2 * CP.left N G p.1 * CP.right N G p.2⁻¹)
  let R := r '' (S ×ˢ T)
  refine Group.IsFinitelyPresented.of_surjective f ?_ ⟨R, (hSf.prod hTf).image _, ?_⟩
  · intro z
    refine ⟨CP.left N G z.left * CP.right N G z.right, ?_⟩
    rw [map_mul]
    exact SemidirectProduct.inl_left_mul_inr_right z
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨⟨n,g⟩, _, rfl⟩
    change f (r (n,g)) = 1
    dsimp only [r]
    rw [map_div, div_eq_one, map_mul, map_mul]
    exact SemidirectProduct.inl_aut g n
  · let q := QuotientGroup.mk' (Subgroup.normalClosure R)
    let a := q.comp (CP.left N G)
    let b := q.comp (CP.right N G)
    have hk : q.ker = Subgroup.normalClosure R := QuotientGroup.ker_mk' _
    have hrel : ∀ n ∈ S, ∀ g ∈ T, a (φ g n) = MulAut.conj (b g) (a n) := by
      intro n hn g hg
      have hmem : r (n, g) ∈ q.ker := by
        rw [hk]
        exact Subgroup.subset_normalClosure ⟨(n, g), ⟨hn, hg⟩, rfl⟩
      rw [MonoidHom.mem_ker] at hmem
      dsimp only [r] at hmem
      rw [map_div, div_eq_one, map_mul, map_mul, map_inv, map_inv] at hmem
      exact hmem
    let d := SemidirectProduct.lift a b (equivariance φ a b hS hT hrel)
    have he : d.comp f = q := by
      apply CP.hom_ext
      · intro n
        simp only [d, f, MonoidHom.comp_apply, CP.lift_left, SemidirectProduct.lift_inl]
        rfl
      · intro g
        simp only [d, f, MonoidHom.comp_apply, CP.lift_right, SemidirectProduct.lift_inr]
        rfl
    intro w hw
    rw [← hk, MonoidHom.mem_ker, ← he, MonoidHom.comp_apply, show f w = 1 from hw, map_one]

theorem fp_prod (N G : Type) [Group N] [Group G]
    [Group.IsFinitelyPresented N] [Group.IsFinitelyPresented G] :
    Group.IsFinitelyPresented (N × G) := by
  have : Group.IsFinitelyPresented (SemidirectProduct N G 1) := fp_semidirect 1
  exact Group.IsFinitelyPresented.equiv SemidirectProduct.mulEquivProd

private def tripleEquiv (A : Type) [Group A] : (Fin 3 → A) ≃* A × A × A where
  toFun f := (f 0, f 1, f 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem fp_wreath (A : Type) [Group A] [Group.IsFinitelyPresented A] :
    Group.IsFinitelyPresented (W A) := by
  have : Group.IsFinitelyPresented (A × A) := fp_prod A A
  have : Group.IsFinitelyPresented (A × A × A) := fp_prod A (A × A)
  have : Group.IsFinitelyPresented (Fin 3 → A) :=
    Group.IsFinitelyPresented.equiv (tripleEquiv A).symm
  exact fp_semidirect (W.act A)

/-- The fixed group used to enumerate moves has a finite presentation. -/
theorem fp_wcp (L : Type) [Group L] [Group.IsFinitelyPresented L] :
    Group.IsFinitelyPresented (W (CP L F)) :=
  fp_wreath (CP L F)

end K516
