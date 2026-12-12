import Mathlib

/-! The product topology on a semidirect product. -/

noncomputable section
namespace K2046

open Topology TopologicalSpace

variable {N G : Type*} [Group N] [Group G] [TopologicalSpace N] [TopologicalSpace G]
    (φ : G →* MulAut N)

instance sdTopology : TopologicalSpace (N ⋊[φ] G) :=
  TopologicalSpace.induced (SemidirectProduct.equivProd (φ := φ)) inferInstance

def sdHomeo : (N ⋊[φ] G) ≃ₜ N × G where
  toEquiv := SemidirectProduct.equivProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr
    (show Continuous (fun p : N × G => p) from continuous_id)

instance sdT2 [T2Space N] [T2Space G] : T2Space (N ⋊[φ] G) :=
  (sdHomeo φ).isEmbedding.t2Space

instance sdSecondCountable [SecondCountableTopology N] [SecondCountableTopology G] :
    SecondCountableTopology (N ⋊[φ] G) :=
  (sdHomeo φ).isEmbedding.secondCountableTopology

instance sdLocallyCompact [LocallyCompactSpace N] [LocallyCompactSpace G] :
    LocallyCompactSpace (N ⋊[φ] G) :=
  (sdHomeo φ).isOpenEmbedding.locallyCompactSpace

instance sdCompact [CompactSpace N] [CompactSpace G] : CompactSpace (N ⋊[φ] G) :=
  (sdHomeo φ).symm.compactSpace

@[fun_prop]
theorem sd_continuous_left : Continuous (SemidirectProduct.left (φ := φ)) :=
  (sdHomeo φ).continuous.fst

@[fun_prop]
theorem sd_continuous_right : Continuous (SemidirectProduct.right (φ := φ)) :=
  (sdHomeo φ).continuous.snd

theorem sd_continuous_mk {X : Type*} [TopologicalSpace X] {f : X → N} {g : X → G}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => (⟨f x, g x⟩ : N ⋊[φ] G) :=
  (sdHomeo φ).symm.continuous.comp (hf.prodMk hg)

theorem sd_isTopologicalGroup [IsTopologicalGroup N] [IsTopologicalGroup G]
    (hφ : Continuous fun p : G × N => φ p.1 p.2) : IsTopologicalGroup (N ⋊[φ] G) where
  continuous_mul := by
    have hl := sd_continuous_left φ
    have hr := sd_continuous_right φ
    change Continuous fun p : (N ⋊[φ] G) × (N ⋊[φ] G) =>
      (⟨p.1.left * φ p.1.right p.2.left, p.1.right * p.2.right⟩ : N ⋊[φ] G)
    exact sd_continuous_mk φ ((hl.comp continuous_fst).mul
      (hφ.comp ((hr.comp continuous_fst).prodMk (hl.comp continuous_snd))))
      ((hr.comp continuous_fst).mul (hr.comp continuous_snd))
  continuous_inv := by
    have hl := sd_continuous_left φ
    have hr := sd_continuous_right φ
    change Continuous fun p : N ⋊[φ] G => (⟨φ p.right⁻¹ p.left⁻¹, p.right⁻¹⟩ : N ⋊[φ] G)
    exact sd_continuous_mk φ (hφ.comp (hr.inv.prodMk hl.inv)) hr.inv

theorem totallyDisconnected_of_continuous_injective {X Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] [TotallyDisconnectedSpace Z]
    {f : X → Z} (hf : Continuous f) (hi : Function.Injective f) : TotallyDisconnectedSpace X :=
  ⟨fun t _ ht _ hx _ hy =>
    hi ((ht.image f hf.continuousOn).subsingleton ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩)⟩

instance sdTotallyDisconnected [TotallyDisconnectedSpace N] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (N ⋊[φ] G) :=
  totallyDisconnected_of_continuous_injective (sdHomeo φ).continuous (sdHomeo φ).injective

end K2046
