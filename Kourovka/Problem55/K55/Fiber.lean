import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-! A nonzero finite module has a nonzero fiber at every minimal prime
over its annihilator. Spanning generators remain spanning in the fiber. -/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct

namespace K55.Fiber
variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

abbrev Components := (Module.annihilator R M).minimalPrimes

theorem components_finite [IsNoetherianRing R] : (Components R M).Finite :=
  Ideal.finite_minimalPrimes_of_isNoetherianRing R _

theorem components_nonempty [Nontrivial M] : Nonempty (Components R M) := by
  apply Ideal.nonempty_minimalPrimes
  intro h
  exact not_subsingleton M (Module.annihilator_eq_top_iff.mp h)

variable {R M}

def point (p : Components R M) : PrimeSpectrum R :=
  ⟨p.val, p.property.1.1⟩

abbrev K (p : Components R M) := (point p).asIdeal.ResidueField

abbrev V (p : Components R M) := K p ⊗[R] M

def project (p : Components R M) : M →ₗ[R] V p :=
  TensorProduct.mk R (K p) M 1

theorem nontrivial [Module.Finite R M] (p : Components R M) : Nontrivial (V p) := by
  apply (Module.mem_support_iff_nontrivial_residueField_tensorProduct (point p)).mp
  exact Module.mem_support_iff_of_finite.mpr p.property.1.2

theorem span_image (p : Components R M) (s : Set M) (hs : Submodule.span R s = ⊤) :
    Submodule.span (K p) (project p '' s) = ⊤ := by
  unfold project
  rw [← Submodule.baseChange_span,hs,Submodule.baseChange_top]

theorem detects [Module.Finite R M] (p : Components R M) {A : Type*} (f : A → M)
    (h : Submodule.span R (Set.range f) = ⊤) : ∃ a, project p (f a) ≠ 0 := by
  classical
  let := nontrivial p
  by_contra! he
  have hle : Submodule.span (K p) (project p '' Set.range f) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨a,rfl⟩, rfl⟩
    exact (Submodule.mem_bot _).mpr (he a)
  rw [span_image p _ h] at hle
  exact top_ne_bot (le_antisymm hle bot_le)

end K55.Fiber
