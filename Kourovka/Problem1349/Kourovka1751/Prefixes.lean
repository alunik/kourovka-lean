import Kourovka1751.PrefixGrowth
import Kourovka1751.Cover

open Set Topology Filter
noncomputable section
namespace K1751
universe u

section
variable {G : Type u} [Group G] [TopologicalSpace G]

theorem pseudo_of_growth {I : Type u} [LinearOrder I] [OrderBot I] {B : Subgroup G}
    [T2Space G] (R : Ranks G I B) (hB : (B : Set G).Countable) (gr : Growth R) : Pseudo G := by
  classical
  obtain ⟨F,hF⟩ := gr
  obtain ⟨b,he⟩ := hB.exists_eq_range ⟨1,B.one_mem⟩
  let U : ℕ → Set G := fun i => {x | (x ∈ B ∨ i < F x) ∧ (x = b i → x = 1)}
  refine ⟨U, ?_, ?_⟩
  · intro n
    have h : ∀ᶠ x in 𝓝 (1 : G), x = b n → x = 1 := by
      by_cases hb : b n = 1
      · exact .of_forall fun x hx => hx.trans hb
      · filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
          (show (1 : G) ∈ ({b n} : Set G)ᶜ from Ne.symm hb)] with x hx hxb
        exact False.elim (hx hxb)
    filter_upwards [hF ⊥ n,h] with x hx hx'
    refine ⟨or_iff_not_imp_left.mpr fun hnb => ?_,hx'⟩
    simpa using (hx hnb).2 1 (le_of_eq ((R.base _).mpr B.one_mem))
  · intro x hx
    have hb : x ∈ B := (hx (F x)).1.resolve_right (lt_irrefl _)
    have hr : x ∈ range b := he ▸ (show x ∈ (B : Set G) from hb)
    obtain ⟨n,rfl⟩ := hr
    exact (hx n).2 rfl

end

/-- A countable relatively open base subgroup at every rank yields both
the growth estimate and the discrete family cover for the coding argument. -/
theorem prefixes {G I : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LinearOrder I] [OrderBot I] [WellFoundedLT I]
    {B : Subgroup G} {k : ℕ} (R : Ranks G I B) (hc : (B : Set G).Countable)
    (hb : Bound G k) : Growth R ∧ Covered (Set.univ : Set G) := by
  have hst := Pfx.stable R
  have gr := Pfx.growth hb hc (NF.words R) hst
  exact ⟨gr, covered R (NF.words R) hc (Pfx.finite_images hb _ hst)
    (pseudo_of_growth R hc gr)⟩

end K1751
