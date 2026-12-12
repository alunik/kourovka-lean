import K21118.Permutation
import K21118.Obstruction

/-! A free subgroup in every kernel of a residually finite cover. -/

set_option autoImplicit false
universe u

namespace K21118

variable {R : Type u} [Group R]

/-- No family of finite images indexed by the words can separate all shifts. -/
private theorem collision (N : F → FiniteIndexNormalSubgroup R) (t : Index → R) :
    ∃ i j : Index, i ≠ j ∧
      ∀ w, QuotientGroup.mk' (N w).toSubgroup (t i) =
        QuotientGroup.mk' (N w).toSubgroup (t j) := by
  choose code hc using fun w : F => Countable.exists_injective_nat (R ⧸ (N w).toSubgroup)
  let record : Index → F → ℕ :=
    fun i w => code w (QuotientGroup.mk' (N w).toSubgroup (t i))
  have h : ¬ Function.Injective record := Function.cantor_injective record
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i, j, hij, hne⟩ := h
  exact ⟨i, j, hne, fun w => hc w (congrFun hij w)⟩

/-- Choose one finite test for each nonidentity word and use a dummy test at 1. -/
private theorem tests [Group.ResiduallyFinite R] (h : F →* R) (hh : Function.Injective h) :
    ∃ N : F → FiniteIndexNormalSubgroup R, ∀ w : F,
      QuotientGroup.mk' (N w).toSubgroup (h w) = 1 → w = 1 := by
  have step (w : F) : ∃ M : FiniteIndexNormalSubgroup R,
      QuotientGroup.mk' M.toSubgroup (h w) = 1 → w = 1 := by
    by_cases hw : w = 1
    · exact ⟨FiniteIndexNormalSubgroup.ofSubgroup ⊤, fun _ => hw⟩
    have hne : h w ≠ 1 := fun e => hw (hh (e.trans (map_one h).symm))
    obtain ⟨M, hm⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (h w) hne
    exact ⟨M, fun he => False.elim (hm ((QuotientGroup.eq_one_iff (N := M.toSubgroup) _).mp he))⟩
  exact Classical.skolem.mp step

/-- For every abstract source group, every residually finite cover of the witness
has a kernel containing a copy of the free group on two generators. -/
theorem free_kernel [Group.ResiduallyFinite R] (π : R →* Witness)
    (hπ : Function.Surjective π) :
    ∃ k : FreeGroup Bool →* π.ker, Function.Injective k := by
  choose lift hlift using hπ
  let h := FreeGroup.lift (fun b : Bool => lift (leftAction (FreeGroup.of b)))
  have hdown : π.comp h = leftAction := by
    apply FreeGroup.ext_hom
    intro b
    simp only [MonoidHom.comp_apply, h, FreeGroup.lift_apply_of, hlift]
  have hinj : Function.Injective h := by
    intro x y he
    apply leftAction_injective
    rw [← hdown, MonoidHom.comp_apply, MonoidHom.comp_apply, he]
  obtain ⟨N, detect⟩ := tests h hinj
  let q (w : F) := QuotientGroup.mk' (N w).toSubgroup
  let t (i : Index) := lift (shift i)
  obtain ⟨i, j, hij, hit⟩ := collision N t
  let d := t i * (t j)⁻¹
  have quiet (w : F) : q w d = 1 := by
    change q w (t i * (t j)⁻¹) = 1
    rw [map_mul, map_inv, show q w (t i) = q w (t j) from hit w, mul_inv_cancel]
  have down : π d = shift i * (shift j)⁻¹ := by
    simp only [d, t, map_mul, map_inv, hlift]
  let s (b : Bool) := lift (shear i (FreeGroup.of b))
  let u (b : Bool) := s b * d * (s b)⁻¹ * d⁻¹
  have silent (w : F) (b : Bool) : q w (u b) = 1 := by
    simp [u, quiet]
  have realize (b : Bool) : π (u b) = leftAction (FreeGroup.of b) := by
    simp only [u, s, map_mul, map_inv, down, hlift, shear_identity hij]
  let k : FreeGroup Bool →* R :=
    FreeGroup.lift fun b : Bool => h (FreeGroup.of b) * (u b)⁻¹
  have hk : π.comp k = 1 := by
    apply FreeGroup.ext_hom
    intro b
    simp only [MonoidHom.comp_apply, k, FreeGroup.lift_apply_of, map_mul, map_inv,
      realize, h, hlift, mul_inv_cancel, MonoidHom.one_apply]
  have eqTests (w : F) : (q w).comp k = (q w).comp h := by
    apply FreeGroup.ext_hom
    intro b
    simp only [MonoidHom.comp_apply, k, FreeGroup.lift_apply_of, map_mul, map_inv,
      silent, inv_one, mul_one]
  have kinj : Function.Injective k := by
    intro x y e
    apply mul_inv_eq_one.mp
    apply detect
    change q (x * y⁻¹) (h (x * y⁻¹)) = 1
    rw [← MonoidHom.comp_apply, ← eqTests, MonoidHom.comp_apply, map_mul k,
      map_inv k, e, mul_inv_cancel, map_one]
  have hmem (w : F) : k w ∈ π.ker := by
    change (π.comp k) w = 1
    rw [hk, MonoidHom.one_apply]
  exact ⟨k.codRestrict π.ker hmem, fun _ _ e => kinj (congrArg Subtype.val e)⟩

/-- Kourovka 21.118, A. Thom, communicated by E. Schesler. -/
theorem kourovka_21_118 :
    ∃ (G : Type) (_ : Group G),
      ¬ ∃ (H : Type u) (_ : Group H) (N : Subgroup H) (_ : N.Normal),
        Group.ResiduallyFinite H ∧
        (∃ μ : Set N → ℝ,
          (∀ s : Set N, 0 ≤ μ s) ∧
          μ Set.univ = 1 ∧
          (∀ s t : Set N, Disjoint s t → μ (s ∪ t) = μ s + μ t) ∧
          (∀ (g : N) (s : Set N), μ ((fun x => g * x) '' s) = μ s)) ∧
        Nonempty ((H ⧸ N) ≃* G) := by
  refine ⟨Witness, inferInstance, ?_⟩
  rintro ⟨H, inst, N, hn, hrf, mean, ⟨e⟩⟩
  let π := e.toMonoidHom.comp (QuotientGroup.mk' N)
  have onto : Function.Surjective π :=
    e.surjective.comp (QuotientGroup.mk'_surjective N)
  obtain ⟨k, hk⟩ := free_kernel π onto
  have ker : π.ker = N := by
    ext x
    change e (x : H ⧸ N) = 1 ↔ x ∈ N
    rw [← map_one e, e.injective.eq_iff, QuotientGroup.eq_one_iff]
  have copy : ∃ f : FreeGroup Bool →* N, Function.Injective f :=
    ker ▸ (show ∃ f : FreeGroup Bool →* π.ker, Function.Injective f from ⟨k, hk⟩)
  obtain ⟨f, hf⟩ := copy
  exact no_mean f hf mean

end K21118
