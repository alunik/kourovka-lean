import K1417.Graph
import K1417.Short
import K1417.Words
import K1417.Scan
import K1417.Transvection

/-! Bardakov's 14.17. The rank is n + 3, with no further assumptions. -/

namespace K1417

theorem presentation {G : Type} [Group G] (χ : ℕ → G →* Multiplicative ℤ)
    (t c : ℕ → G) (fin : ∀ g, Set.Finite {i | χ i g ≠ 1})
    (unit : ∀ i j, χ i (t j) = if i = j then Multiplicative.ofAdd 1 else 1)
    (hc : Set.range c = payloads χ) :
    Presents (letters (fun j => t (j+2)) c) ∧ Essential (letters (fun j => t (j+2)) c) := by
  let ψ := fun j : ℕ => χ (j+2)
  let s := fun j : ℕ => t (j+2)
  have hu (i j : ℕ) : ψ i (s j) = if i = j then Multiplicative.ofAdd 1 else 1 := by
    simp [ψ, s, unit]
  have hf (g : G) : Set.Finite {i | ψ i g ≠ 1} := by
    have hi : Function.Injective (fun j : ℕ => j + 2) := fun _ _ h => Nat.add_right_cancel h
    exact (fin g).preimage hi.injOn
  have hz (j i : ℕ) : ψ i (c j) = 1 := by
    have hj : c j ∈ payloads χ := hc ▸ Set.mem_range_self j
    exact hj.1 i
  obtain ⟨he, hi, hp, hb, hk⟩ := words χ t c unit hc
  refine ⟨graph_step _ (Radius.onto ψ s _ hf hu hi hp hk) hi ?_, he⟩
  intro P _ d p
  exact Radius.inject ψ s c hu hz hi hp hb hk d p

theorem kourovka_14_17 (n : ℕ) : Answer n := by
  have := K_countable n
  have unit (i j : ℕ) :
      chi n i (transvection n j) = if i = j then Multiplicative.ofAdd 1 else 1 :=
    chi_tail n j i _ (transvection_X n j)
  have nonempty : (payloads (chi n)).Nonempty :=
    ⟨1, fun _ => map_one _, Or.inl (map_one _)⟩
  obtain ⟨c, h⟩ := (Set.to_countable _).exists_eq_range nonempty
  exact ⟨chi n, transvection n, chi_finite n, unit, transvection_X n, transvection_fixed n,
    ⟨c, h.symm⟩, fun d => presentation (chi n) (transvection n) d (chi_finite n) unit⟩

end K1417
