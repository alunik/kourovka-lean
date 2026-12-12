import ProdMin.FromAlphabet
import ProdMin.Amplify
import ProdMin.Alphabet
import ProdMin.Strong

set_option autoImplicit false
open Filter Topology

/-- A negative answer to Kourovka 21.103. Even a countable product of
locally compact, Raikov-complete minimal groups can fail to be minimal.
Lean orders topologies by reverse inclusion of their open sets. -/
theorem ProdMin.kourovka_21_103 :
    ∃ (G : ℕ → Type) (_ : ∀ n, Group (G n)) (t : ∀ n, TopologicalSpace (G n)),
      (∀ n, T2Space (G n) ∧ IsTopologicalGroup (G n) ∧ LocallyCompactSpace (G n) ∧
        (∀ F : Filter (G n), F.NeBot →
          Tendsto (fun p : G n × G n => p.1⁻¹ * p.2) (F ×ˢ F) (𝓝 1) →
          Tendsto (fun p : G n × G n => p.2 * p.1⁻¹) (F ×ˢ F) (𝓝 1) →
          ∃ a : G n, F ≤ 𝓝 a) ∧
        (∀ s : TopologicalSpace (G n), t n ≤ s → @T2Space (G n) s →
          @IsTopologicalGroup (G n) s _ → s = t n)) ∧
      ¬ (∀ s : TopologicalSpace (∀ n, G n), @Pi.topologicalSpace ℕ G t ≤ s →
        @T2Space (∀ n, G n) s → @IsTopologicalGroup (∀ n, G n) s _ →
        s = @Pi.topologicalSpace ℕ G t) := by
  change ProdMin.Counterexample
  obtain ⟨I, ord, wf, reg, ne, nm, card, D, hD⟩ := ProdMin.prepare
  obtain ⟨A⟩ := ProdMin.amplify card D hD (ProdMin.Strong.prOne card)
  exact ProdMin.from_alphabet A
