import K2047.Boundary
import K2047.Cylinders
import K2047.Faith
import K2047.Glue
import K2047.Mass

/-! A counterexample to Le Boudec and Matte Bon's Kourovka Notebook problem 20.47. -/
set_option autoImplicit false
open MeasureTheory
namespace K2047

/-- A rank-seven free group acts faithfully and minimally on Cantor space.
Every probability orbit accumulates on every Dirac measure. Points with
trivial stabilizer are not dense. -/
theorem kourovka_20_47 :
    ∃ (I : Type) (_ : Fintype I) (Y : Type) (_ : TopologicalSpace Y)
      (_ : MeasurableSpace Y) (_ : BorelSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (ρ : FreeGroup I →* (Y ≃ₜ Y)),
      Fintype.card I = 7 ∧ Nonempty (Y ≃ₜ (ℕ → Bool)) ∧
      Function.Injective ρ ∧
      (∀ y : Y, Dense (Set.range fun g : FreeGroup I => ρ g y)) ∧
      (∀ μ : ProbabilityMeasure Y, ∀ y : Y,
        (⟨Measure.dirac y, inferInstance⟩ : ProbabilityMeasure Y) ∈
          closure (Set.range fun g : FreeGroup I => μ.map (ρ g))) ∧
      ¬ Dense {y : Y | ∀ g : FreeGroup I, ρ g y = y → g = 1} := by
  obtain ⟨f, hshift, hprefix, htransfer⟩ := generators iso
  have hc := mass f (squeeze_of_prefixes f hprefix) htransfer small_open
  exact ⟨A, inferInstance, X, inferInstance, inferInstance, borelX, inferInstance,
    inferInstance, FreeGroup.lift f, by simp [A], ⟨codeX⟩, faithful f hshift,
    minimal _ hc, weak _ hc, fixed_open f htransfer⟩

end K2047
