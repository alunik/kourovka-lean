import Kourovka1489.GradedFusionWeights
import Kourovka1489.Adjacent
import Kourovka1489.WeightsGenerators

/-!
# Nonsymmetry of the bracket across a free double

If the following singleton is free, fusion there lets us prescribe a
nontrivial commutator with a lift of a predecessor vector. Its other
argument must belong to the derived group, by the incoming action
between planes, as proved in Adjacent.derived_onto. This gives a nonzero degree-two action.
-/

namespace Kourovka1489.Three

open Kourovka1489.Graded Weights Finset
open scoped commutatorElement

variable {G : Type*} [Group G] [Finite G] {p b j : ℕ} [Fact p.Prime] {f : ℕ → ℕ}

theorem second_active (hG : IsPGroup p G) (hf : Profile G p f)
    (hw : width G p 0 = 2) (hd : j+1 ∈ doublesAt G p f b)
    (hs : width G p (j+2) = 1) (hfree : f (j+3) = f (j+2))
    {z : ModLie G p} (hz : z ∈ W G p (j+1)) (hn : z ≠ 0) :
    ∃ w ∈ W G p 2, ⁅z,w⁆ ≠ 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨y,hy,rfl⟩ := (mem_W_iff _).mp hz
  have hyv : y ∉ gamma G (j+1) := by
    intro hm
    exact hn (by rw [(symb_eq_zero hy).mpr hm,map_zero])
  have heven : level G p (j+2) % 2 = 0 := by
    rw [level_succ, (mem_filter.mp hd).2.2.2]
    have := even_at_double G hp hG hf hd
    omega
  obtain ⟨v,hv,hv₀⟩ := exists_ne_zero_of_singleton hG hs
  obtain ⟨t,ht,rfl⟩ := (mem_W_iff _).mp hv
  obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp hd).2
  have onto := Adjacent.derived_onto G hp hG hw h₃
    (free_double G hp hf (h₂.trans h₁.symm) h₃)
    (free_odd G hp hf hfree hs heven) hy hyv
  obtain ⟨g,hg⟩ := onto (proj ht).toMul
  refine ⟨_,reduce_mem_W p g.property,?_⟩
  rw [reduce_lie,lie_symb hy g.property]
  have he : proj (cmem hy g.property) = proj ht := congrArg Additive.ofMul hg
  rw [symb,he]
  exact hv₀

theorem nonsymmetric (hG : IsPGroup p G) (hf : Profile G p f)
    (hw : width G p 0 = 2) (hd : j+1 ∈ doublesAt G p f b)
    (hs : width G p (j+2) = 1) (hfree : f (j+3) = f (j+2))
    {z : ModLie G p} (hz : z ∈ W G p (j+1)) (hn : z ≠ 0)
    {u v : ModLie G p} (P : Generators (W G p) u v) : ⁅z,⁅v,u⁆⁆ ≠ 0 := by
  obtain ⟨w,hw',hw₀⟩ := second_active hG hf hw hd hs hfree hz hn
  intro he
  let M := Jacobi.bracketMap (ZMod p) z
  have he₁ : M ⁅v,u⁆ = 0 := he
  have he₂ : M ⁅u,v⁆ = 0 := by rw [← lie_skew u v, map_neg, he₁, neg_zero]
  have hle : W G p 2 ≤ LinearMap.ker (Jacobi.bracketMap (ZMod p) z) := by
    rw [(generated G p).next 1 (by decide)]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,e,rfl⟩
    obtain ⟨a,b,hab⟩ := P.spans x hx
    obtain ⟨c,d,hcd⟩ := P.spans (gen G p e) ((generated G p).first e)
    change M ⁅x,gen G p e⁆ = 0
    rw [← hab,← hcd]
    simp only [add_lie,lie_add,smul_lie,lie_smul,lie_self,map_add,map_smul,map_zero,
      he₁,he₂,smul_zero,add_zero,zero_add]
  exact hw₀ (hle hw')

end Kourovka1489.Three
