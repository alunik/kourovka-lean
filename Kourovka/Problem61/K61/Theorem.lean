import K61.Classification
import K61.Prime
import K61.Seed
import K61.Path
import K61.Bound
import K61.Realize

namespace K61
universe u v

/-- Kourovka Notebook 6.1 (Antonov and Sesekin).
Classification by directed unions with finite diagonal tests, the prime
stabilizer criterion, comparison of presentations and unrestricted seeds. -/
theorem kourovka_6_1 (G : Type u) [Group G] (T : Type v) [Group T] :
    ((LocFin G ∧ Weak G) ↔ ∃ D : Set (Subgroup G), Admissible D) ∧
    (∀ H K : Subgroup G, Finite H → Finite K → (Diag H K ↔ PrimeTest H K)) ∧
    (∀ (D : Set (Subgroup G)) (E : Set (Subgroup T)), Cover D → Cover E →
      (Nonempty (G ≃* T) ↔ Compatible D E)) ∧
    (Finite G → ∃ K : Type u, ∃ _ : Group K, Finite K ∧
      ∃ f : G →* K, Function.Injective f ∧ Diag f.range ⊤) := by
  refine ⟨classification G, ?_, fun _ _ hD hE => iso_iff_compatible hD hE, ?_⟩
  · intro H K hH hK
    exact (diag_iff_sep H K).trans (sep_iff_prime H K)
  · intro hG
    obtain ⟨K, inst, hK, f, inj, sep⟩ := seed G
    exact ⟨K, inst, hK, f, inj, (diag_iff_sep _ _).mpr sep⟩

end K61
