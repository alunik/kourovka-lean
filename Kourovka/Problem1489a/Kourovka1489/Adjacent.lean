import Kourovka1489.AdjacentWidth
import Kourovka1489.DoubleCriterion

/-!
# Adjacent free double steps in a two-generator group

If the abelianization has order p², two consecutive free double steps
admit no further free step within the lower central series.
-/

namespace Kourovka1489.Adjacent

open Finset
open scoped commutatorElement

universe u

variable (G : Type u) [Group G] [Finite G] {p i j k b : ℕ} {f : ℕ → ℕ}

/-- The fusion property forces a central commutator map to be onto
when every representative attaining this layer lies in the given source. -/
theorem bracket_onto (hp : p.Prime) (hg : IsPGroup p G)
    (h : i+j+1 = k) {x : G} (hx : x ∈ gamma G i) (hn : x ∉ gamma G k)
    (he : Nat.card (ConjClasses («prefix» G (k+1))) =
      Nat.card (ConjClasses («prefix» G k)) + p ^ width G p k - 1)
    (hpre : ∀ y : G, ⁅x,y⁆ ∈ gamma G k → y ∈ gamma G j) :
    Function.Surjective (bracket G h hx) := by
  intro v
  obtain ⟨z,hz,hv⟩ := v.property
  obtain ⟨y,hy⟩ := prefix_commutator_mod G hp hg he hn hz
  have hle : gamma G (k+1) ≤ gamma G k :=
    Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ _)
  have hc : ⁅x,y⁆ ∈ gamma G k := by
    simpa only [div_mul_cancel] using (gamma G k).mul_mem (hle hy) hz
  refine ⟨⟨y,hpre y hc⟩, Subtype.ext ?_⟩
  exact (QuotientGroup.eq_iff_div_mem.mpr hy).trans hv

/-- A nonzero element of the earlier double must bracket onto the final
layer already from the derived subgroup. -/
theorem derived_onto (hp : p.Prime) (hg : IsPGroup p G)
    (h0 : width G p 0 = 2) (h1 : width G p (i+1) = 2)
    (he1 : Nat.card (ConjClasses («prefix» G (i+1+1))) =
      Nat.card (ConjClasses («prefix» G (i+1))) + p ^ width G p (i+1) - 1)
    (he2 : Nat.card (ConjClasses («prefix» G (i+2+1))) =
      Nat.card (ConjClasses («prefix» G (i+2))) + p ^ width G p (i+2) - 1)
    {x : G} (hx : x ∈ gamma G i) (hn : x ∉ gamma G (i+1)) :
    Function.Surjective (bracket G (j := 1) (k := i+2) rfl hx) := by
  have hs := bracket_onto G hp hg (i := i) (j := 0) (k := i+1) rfl hx hn he1
    (fun y _ => Subgroup.mem_top y)
  have hle : gamma G (i+2) ≤ gamma G (i+1) :=
    Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ _)
  apply bracket_onto G hp hg (i := i) (j := 1) (k := i+2) rfl hx (fun h => hn (hle h)) he2
  intro y hy
  exact mem_next_of_comm G hp hg (i := i) (j := 0) (k := i+1) rfl hx hs (by omega)
    (Subgroup.mem_top y) hy

/-- A wide source and a wide next layer cannot have fusion at both
of the following two steps. -/
theorem no_fusion (hp : p.Prime) (hg : IsPGroup p G)
    (h0 : width G p 0 = 2) (hw : width G p i = 2) (h1 : width G p (i+1) = 2)
    (ht : i+2 < Group.nilpotencyClass G)
    (he1 : Nat.card (ConjClasses («prefix» G (i+1+1))) =
      Nat.card (ConjClasses («prefix» G (i+1))) + p ^ width G p (i+1) - 1)
    (he2 : Nat.card (ConjClasses («prefix» G (i+2+1))) =
      Nat.card (ConjClasses («prefix» G (i+2))) + p ^ width G p (i+2) - 1) : False := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hg.isNilpotent
  obtain ⟨x,hx,hn⟩ := Set.exists_of_ssubset
    (show (gamma G (i+1) : Set G) ⊂ (gamma G i : Set G) from gamma_lt G (by omega))
  have hs := derived_onto G hp hg h0 h1 he1 he2 hx hn
  have hlow := bracket_width G hp hg (i := i) (j := 1) (k := i+2) rfl hx hs
  have h₂ := width_one_le G hp hg h0
  have hpos := width_pos G hp hg ht
  obtain ⟨z,hz,hzn⟩ := Set.exists_of_ssubset
    (show (gamma G 2 : Set G) ⊂ (gamma G 1 : Set G) from gamma_lt G (by omega))
  have hup : width G p i ≤ width G p (i+2) := by
    apply width_le_of_bracket G hp hg (i := 1) (j := i) (by omega) hz
    intro y hy hc
    by_contra hyn
    have hyz := derived_onto G hp hg h0 h1 he1 he2 hy hyn
    have hc' : ⁅y,z⁆ ∈ gamma G (i+2+1) := by
      rw [← commutatorElement_inv]
      exact (gamma G (i+2+1)).inv_mem hc
    exact hzn (mem_next_of_comm G hp hg (i := i) (j := 1) (k := i+2) rfl hy hyz
      (by omega) hz hc')
  omega

/-- Two adjacent free doubles terminate their free interval when the
abelianization has order p². -/
theorem no_free_after_pair (hp : p.Prime) (hg : IsPGroup p G) (hf : Profile G p f)
    (h0 : width G p 0 = 2) (hi : i ∈ doublesAt G p f b)
    (hi' : i+1 ∈ doublesAt G p f b) (ht : i+2 < Group.nilpotencyClass G)
    (he : f (i+2+1) = f (i+2)) : False := by
  obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp hi').2
  have hpar := even_at_double G hp hg hf hi'
  have hev : level G p (i+2) % 2 = 0 := by
    rw [show i+2 = i+1+1 by omega, level_succ, h₃]
    omega
  apply no_fusion G hp hg h0 (mem_filter.mp hi).2.2.2 h₃ ht
    (free_double G hp hf (h₂.trans h₁.symm) h₃)
  have hpos := width_pos G hp hg ht
  have hle := width_le_two G hp hg hf he
  rcases (show width G p (i+2) = 1 ∨ width G p (i+2) = 2 by omega) with h | h
  · exact free_odd G hp hf he h hev
  · exact free_double G hp hf he h

end Kourovka1489.Adjacent
