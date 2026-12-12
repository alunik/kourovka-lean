import K1484.Negative
import K1484.Changes
import K1484.Torus
import K1484.FreeVariety

/-! Timoshenko's Kourovka 14.84(a,b). Both witnesses use the same element. -/
namespace K1484
open Aff

theorem notebook_14_84 :
    ∃ (G : Type) (_ : Group G) (h : F G 3),
      ¬ Primitive h ∧
      (∃ α : F G 3 →* F G 3, Function.Injective α ∧ α h = gen G 2) ∧
      (∃ β : F G 4 ≃* F G 4, β (gen G 2) = inc34 G h) := by
  obtain ⟨R,rR,dom,charR,H,⟨D⟩⟩ := exists_torus
  refine ⟨Aff H, inferInstance, exampleWord (Aff H), nonprimitive D, ?_, ?_⟩
  · refine ⟨subst alpha words_alpha, subst_injective alpha words_alpha ?_, ?_⟩
    · intro x
      obtain ⟨e, y, he, hy⟩ := alpha_scale D x
      exact ⟨y, scale e, scale_injective he, hy⟩
    · apply word_ext
      intro x
      exact alpha_hw D x
  · refine ⟨substEquiv beta gamma words_beta words_gamma (gamma_beta D) (beta_gamma D), ?_⟩
    rfl

/-- Equivalent formulation in terms of inclusion in bases defined by the
universal property, plus the standard embedding and its image. -/
theorem notebook_14_84_bases :
    ∃ (G : Type) (_ : Group G) (h : F G 3),
      Nontrivial G ∧
      (¬ ∃ b : Fin 3 → F G 3, IsFreeBasis G b ∧ ∃ i, b i = h) ∧
      (∃ α : F G 3 →* F G 3, Function.Injective α ∧
        ∃ b : Fin 3 → F G 3, IsFreeBasis G b ∧ ∃ i, b i = α h) ∧
      Function.Injective (inc34 G) ∧
      (inc34 G).range = Subgroup.closure (Set.range (fun i : Fin 3 => gen G i.castSucc)) ∧
      (∃ b : Fin 4 → F G 4, IsFreeBasis G b ∧ ∃ i, b i = inc34 G h) := by
  obtain ⟨G, gG, h, hn, ⟨α, hi, ha⟩, ⟨β, hb⟩⟩ := notebook_14_84
  refine ⟨G, gG, h, nontrivial_of_nonprimitive 2 h hn, ?_,
    ⟨α, hi, ?_⟩, inc34_injective G, incSucc_range G 3, ?_⟩
  · exact fun he => hn ((primitive_iff_basis h).mpr he)
  · exact ⟨gen G, gen_isFreeBasis G 3, 2, ha.symm⟩
  · exact (primitive_iff_basis _).mp ⟨2, β, hb⟩

end K1484
