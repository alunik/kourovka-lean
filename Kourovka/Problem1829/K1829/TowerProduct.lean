import K1829.TowerFixed
import K1829.Common

set_option autoImplicit false

namespace K1829.Tower
open SemidirectProduct Projection

variable {F : GClass} {p q r : ℕ} {V R W : Type} [Group V] [Group R] [Group W]
  [Finite V] [Finite R] [Finite W]
  (φ : R →* MulAut V) (d : (V ⋊[φ] R) →* MulAut W)

omit [Finite V] [Finite R] in
theorem normalizerInClass (h : Rules F) (cR : ∀ u v : R, Commute u v)
    (hX : F (V ⋊[φ] R)) (hW : IsPGroup q W)
    (hw : ∀ (Y : Type) [Group Y] [Finite Y], IsPGroup q Y → ∀ a : R →* MulAut Y, F (Y ⋊[a] R)) :
    F (topNormalizer d inl) := by
  have fCR := hw (fixed d inl) (hW.to_subgroup _) (restricted φ d)
  have fCX := h.of_injective_normal (h.prod hX fCR)
    (fiber (restricted φ d) rightHom) (fiber_injective _ _)
    (normal_fiber _ _ cR)
  rw [← fixedEmbed_range φ d]
  exact viaRange h _ (fixedEmbed_injective φ d) fCX

theorem abnormal_top (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hv : IsPGroup p V) (hW : IsPGroup q W) :
    Abnormal (topNormalizer d inl) := by
  let : Finite (V ⋊[φ] R) := finiteSD φ
  let : Finite (W ⋊[d] (V ⋊[φ] R)) := finiteSD d
  apply abnormal_normalizer hp (inside d inl).range (push d inl).range
    (normal_push d _ (inl_normal φ)) (inside_le _ _)
  · exact hv.of_equiv (MonoidHom.ofInjective (inside_inj d _ inl_injective))
  · exact no_dvd_inside d _ inl_injective hp hq hne hW

omit [Finite W] in
theorem abnormal_other (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hv : IsPGroup p V) (hR : Nat.card R = r) (hfree : FixedFree φ) :
    Abnormal (push d inr).range := by
  let : Finite (V ⋊[φ] R) := finiteSD φ
  have hrR : IsPGroup r R := IsPGroup.of_card (hR.trans (pow_one r).symm)
  have ha := abnormal_sylow hr (inr : R →* V ⋊[φ] R).range
    (hrR.of_equiv (MonoidHom.ofInjective inr_injective)) (prime_not_index hr hp hpr.symm φ hv)
  have he : Subgroup.normalizer ((inr : R →* V ⋊[φ] R).range : Set (V ⋊[φ] R)) =
      (inr : R →* V ⋊[φ] R).range := by
    apply Subgroup.ext
    intro x
    rw [normalizer_inr_iff]
    constructor
    · intro hx
      exact ⟨x.right, SemidirectProduct.ext (hfree x.left hx).symm rfl⟩
    · rintro ⟨u,rfl⟩ t
      exact map_one _
  rw [he] at ha
  rw [range_push]
  exact ha.comap _ rightHom_surjective

omit [Finite W] [Finite V] [Finite R] in
theorem factor : Covers (topNormalizer d inl) (push d inr).range := by
  intro g
  refine ⟨inr g.right, inr_mem_topNormalizer d _ (inl_normal φ) _,
    (inr g.right)⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
  rw [range_push, Subgroup.mem_comap]
  have he : rightHom ((inr g.right : W ⋊[d] (V ⋊[φ] R))⁻¹ * g) = 1 := by
    change ((inr g.right : W ⋊[d] (V ⋊[φ] R))⁻¹ * g).right = 1
    rw [mul_right, inv_right, right_inr, inv_mul_cancel]
  rw [he]
  exact Subgroup.one_mem _

theorem baseInClass (h : Rules F) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hne : p ≠ q) (hpr : p ≠ r) (hall : AllP F q)
    (hv : IsPGroup p V) (hR : Nat.card R = r) (hfree : FixedFree φ)
    (hX : F (V ⋊[φ] R)) (hW : IsPGroup q W)
    (hw : ∀ (Y : Type) [Group Y] [Finite Y], IsPGroup q Y → ∀ a : R →* MulAut Y, F (Y ⋊[a] R)) :
    F (W ⋊[d.comp inl] V) := by
  let : Fact r.Prime := ⟨hr⟩
  let : IsCyclic R := isCyclic_of_prime_card hR
  let : Finite (V ⋊[φ] R) := finiteSD φ
  let : Finite (W ⋊[d] (V ⋊[φ] R)) := finiteSD d
  have hA := normalizerInClass φ d h (fun u v => mul_comm' u v) hX hW hw
  have hB := viaRange h (push d inr) (push_inj _ _ inr_injective) (hw W hW _)
  have hG := h.abnormal _ _ (solvableSD d (h.solv (hall W hW)) (h.solv hX))
    (abnormal_top φ d hp hq hne hv hW) (abnormal_other φ d hp hr hpr hv hR hfree)
    hA hB (factor φ d)
  exact h.of_injective_normal hG (push d inl) (push_inj _ _ inl_injective)
    (normal_push _ _ (inl_normal φ))

omit [Finite W] [Finite V] [Finite R] in
/-- Restrict the top action to any embedded subgroup of the abelian layer. -/
theorem smallInClass (h : Rules F) (hc : ∀ v w : V, Commute v w)
    {U : Type} [Group U] (i : U →* V) (hi : Function.Injective i)
    (hWV : F (W ⋊[d.comp inl] V)) :
    F (W ⋊[d.comp (inl.comp i)] U) := by
  have hn : i.range.Normal := by
    constructor
    intro z hz v
    rw [(hc v z).eq, mul_assoc, mul_inv_cancel, mul_one]
    exact hz
  exact h.of_injective_normal hWV (push (d.comp inl) i)
    (push_inj _ _ hi) (normal_push _ _ hn)

end K1829.Tower
