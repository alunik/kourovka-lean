import K516.Ping

/-!
Common separating matrix coefficients for countable groups.
Baire's theorem supplies first a vector and then a linear functional avoiding
countably many proper kernels. A trivial one-dimensional summand makes the
coefficient vanish at the identity.
-/

noncomputable section
namespace K516.Ping

private theorem avoid {E F I : Type} [Countable I] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [AddCommGroup F] [Module ℂ F]
    (u : I → E →ₗ[ℂ] F) (hu : ∀ i, u i ≠ 0) :
    ∃ v : E, ∀ i, u i v ≠ 0 := by
  let S (i : I) := ((u i).ker : Set E)ᶜ
  have ho (i : I) : IsOpen (S i) :=
    ((u i).ker.closed_of_finiteDimensional).isOpen_compl
  have hd (i : I) : Dense (S i) := by
    apply interior_eq_empty_iff_dense_compl.mp
    apply Set.not_nonempty_iff_eq_empty.mp
    intro h
    exact hu i (LinearMap.ker_eq_top.mp ((u i).ker.eq_top_of_nonempty_interior' h))
  obtain ⟨v, hv⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  exact ⟨v, fun i => Set.mem_iInter.mp hv i⟩

variable {G : Type} [Group G] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E]

private def withOne (f : G →* Module.End ℂ E) : G →* Module.End ℂ (E × ℂ) where
  toFun g := (f g).prodMap 1
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl

private theorem separating [Countable G] (f : G →* Module.End ℂ E)
    (hf : Function.Injective f) :
    ∃ a : E × ℂ, ∃ b : (E × ℂ) →ₗ[ℂ] ℂ,
      b a = 0 ∧ ∀ g : G, g ≠ 1 → b (withOne f g a) ≠ 0 := by
  let I := {g : G // g ≠ 1}
  let u (g : I) : Module.End ℂ E := f g.val - 1
  have hu (g : I) : u g ≠ 0 := by
    intro h
    exact g.property (hf ((sub_eq_zero.mp h).trans (map_one f).symm))
  obtain ⟨v, hv⟩ := avoid u hu
  let eval (g : I) : (E →L[ℂ] ℂ) →ₗ[ℂ] ℂ :=
    (ContinuousLinearMap.apply ℂ ℂ (u g v)).toLinearMap
  have he (g : I) : eval g ≠ 0 := by
    obtain ⟨d, -, hd⟩ := exists_dual_vector ℂ (u g v) (norm_ne_zero_iff.mpr (hv g))
    intro eq
    have hz : d (u g v) = 0 := DFunLike.congr_fun eq d
    exact (norm_ne_zero_iff.mpr (hv g)) (RCLike.ofReal_eq_zero.mp (hd.symm.trans hz))
  obtain ⟨d, hd⟩ := avoid eval he
  let b : (E × ℂ) →ₗ[ℂ] ℂ :=
    d.toLinearMap.comp (LinearMap.fst ℂ E ℂ) -
      (LinearMap.snd ℂ E ℂ).smulRight (d v)
  refine ⟨(v, 1), b, ?_, ?_⟩
  · change d v - (1 : ℂ) • d v = 0
    simp
  · intro g hg
    have hx : d (f g v - v) ≠ 0 := hd ⟨g, hg⟩
    change d (f g v) - (1 : ℂ) • d v ≠ 0
    simpa only [map_sub, one_smul] using hx

variable {L R : Type} [Group L] [Group R]
    {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]

private def blocks (f : L →* Module.End ℂ V) (g : R →* Module.End ℂ W) :
    (L × R) →* Module.End ℂ (V × W) where
  toFun z := (f z.1).prodMap (g z.2)
  map_one' := by simp only [Prod.fst_one, Prod.snd_one, map_one]; rfl
  map_mul' _ _ := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; rfl

private theorem blocks_injective {f : L →* Module.End ℂ V} {g : R →* Module.End ℂ W}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (blocks f g) := by
  intro x y h
  apply Prod.ext
  · apply hf
    ext v
    exact congrArg Prod.fst (DFunLike.congr_fun h (v, 0))
  · apply hg
    ext w
    exact congrArg Prod.snd (DFunLike.congr_fun h (0, w))

private theorem faithful (h : ComplexLinear G) :
    ∃ (n : ℕ) (f : G →* Module.End ℂ (Fin n → ℂ)), Function.Injective f := by
  obtain ⟨n, ρ, hρ⟩ := h
  let f : G →* Module.End ℂ (Fin n → ℂ) :=
    Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp ρ)
  refine ⟨n, f, ?_⟩
  intro x y e
  apply hρ
  apply Units.val_injective
  exact Matrix.toLinAlgEquiv'.injective e

private theorem linear_of_injective (f : G →* Module.End ℂ E) (hf : Function.Injective f) :
    ComplexLinear G := by
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ E)
  refine ⟨Module.finrank ℂ E, (e.toMonoidHom.comp f).toHomUnits, ?_⟩
  intro x y h
  exact hf (e.injective (congrArg Units.val h))

end K516.Ping

namespace K516
open Ping

/-- Countable complex linear groups have complex linear free product. -/
theorem ComplexLinear.cp {L X : Type} [Group L] [Group X] [Countable L] [Countable X]
    (hL : ComplexLinear L) (hX : ComplexLinear X) : ComplexLinear (CP L X) := by
  obtain ⟨m, f, hf⟩ := faithful hL
  obtain ⟨n, g, hg⟩ := faithful hX
  obtain ⟨a, b, h, hab⟩ := separating (blocks f g) (blocks_injective hf hg)
  let ρ := withOne (blocks f g)
  let A := ρ.comp (MonoidHom.inl L X)
  let B := ρ.comp (MonoidHom.inr L X)
  have hA (l : L) (hl : l ≠ 1) : b (A l a) ≠ 0 :=
    hab (l, 1) (fun e => hl (congrArg Prod.fst e))
  have hB (x : X) (hx : x ≠ 1) : b (B x a) ≠ 0 :=
    hab (1, x) (fun e => hx (congrArg Prod.snd e))
  obtain ⟨k, hk⟩ := exists_embedding A B h hA hB
  exact linear_of_injective k hk

end K516

