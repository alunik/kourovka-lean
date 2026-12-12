import K196.Nonstar
import K196.FreePair
import K196.Double
import K196.Star

/-!
# Azarian's conjecture, Kourovka 19.6(b)

The two factors are subgroups in a common ambient group. Their intersection
is the amalgamated subgroup. Properness, generation and the reduced word
criterion are the internal definition of a proper amalgamated free product.
See also ProperAmalgam.pushout for the external mapping property.
-/
namespace K196
open Subgroup
variable {G : Type*} [Group G] {A : Bool → Subgroup G}

private lemma finite_case (hA : ProperAmalgam A)
    {Q : Type*} [Group Q] [Finite Q] (π : G →* Q) (hp : Function.Surjective π)
    (hb : ∀ i, (edge A).map π < (A i).map π) :
    (lower G).map π ≤ (edge A).map π := by
  by_cases h3 : ∃ i, 2 < ((edge A).map π).relIndex ((A i).map π)
  · exact nonstar hA π hp hb h3
  refine Double.both_two hA π hp (fun i => ?_)
  have h1 : ((edge A).map π).relIndex ((A i).map π) ≠ 1 :=
    fun h => (hb i).not_ge (Subgroup.relIndex_eq_one.mp h)
  have h0 : 0 < ((edge A).map π).relIndex ((A i).map π) :=
    Nat.pos_of_ne_zero (((edge A).map π).subgroupOf ((A i).map π)).index_ne_zero_of_finite
  have h2 : ¬ 2 < ((edge A).map π).relIndex ((A i).map π) := fun h => h3 ⟨i, h⟩
  omega

private lemma escape {T H : Subgroup G} (h : ¬ T ≤ profClose H) :
    ∃ t ∈ T, t ∉ profClose H := Set.not_subset.mp h

private lemma separated (hA : ProperAmalgam A) (h : ∀ i, ¬ A i ≤ profClose (edge A)) :
    lower G ≤ profClose (edge A) := by
  by_contra hn
  obtain ⟨x,hx,hxn⟩ := escape hn
  obtain ⟨a,ha,han⟩ := escape (h true)
  obtain ⟨b,hb,hbn⟩ := escape (h false)
  obtain ⟨K,hK⟩ := separate_list (edge A) [x,a,b] (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl|rfl|rfl <;> assumption)
  let π := QuotientGroup.mk' K.toSubgroup
  have outside (z : G) (hz : z ∈ [x,a,b]) : π z ∉ (edge A).map π := by
    intro he
    have ht : z ∈ ((edge A).map π).comap π := he
    rw [Subgroup.comap_map_eq, sup_comm] at ht
    dsimp [π] at ht
    rw [QuotientGroup.ker_mk'] at ht
    exact hK z hz ht
  have hbig (i : Bool) : (edge A).map π < (A i).map π := by
    refine lt_of_le_not_ge (Subgroup.map_mono (edge_le_side A i)) ?_
    intro hle
    cases i
    · exact outside b (by simp) (hle (Subgroup.mem_map_of_mem π hb))
    · exact outside a (by simp) (hle (Subgroup.mem_map_of_mem π ha))
  exact outside x (by simp) (finite_case hA π (QuotientGroup.mk'_surjective _) hbig
    (Subgroup.mem_map_of_mem π hx))

/-- Matching the original definition with arbitrary subsets of G. -/
theorem mem_lower_iff_subsets (x : G) : x ∈ lower G ↔
    ∀ S : Set G, (Subgroup.closure (insert x S)).FiniteIndex →
      (Subgroup.closure S).FiniteIndex := by
  have formula (S : Set G) :
      Subgroup.closure (insert x S) = Subgroup.closure S ⊔ zpowers x := by
    rw [zpowers_eq_closure, ← Subgroup.closure_union, Set.union_singleton]
  simp only [formula]
  refine ⟨fun hx S => mem_lower.mp hx _, fun h => mem_lower.mpr (fun S => ?_)⟩
  simpa only [Subgroup.closure_eq] using h (S : Set G)

/-- Every non-near generator lies in the amalgamated subgroup. -/
theorem kourovka_19_6b (A : Bool → Subgroup G) (hA : ProperAmalgam A)
    [Group.ResiduallyFinite G] (law : HasLaw (edge A)) : lower G ≤ edge A := by
  by_cases big : ∃ i, ∃ a ∈ A i, a ∉ A (!i) ∧ ∃ c ∈ A i, c ∉ A (!i) ∧ a⁻¹ * c ∉ A (!i)
  · by_contra hn
    apply free_contra hA big (lower G) hn (profClose (edge A)) (law_profClose law)
    intro x hx
    by_cases hd : ∃ i, A i ≤ profClose (edge A)
    · obtain ⟨i,hi⟩ := hd
      exact star_power hA i hi hx
    · exact ⟨1, Nat.one_pos, by rw [pow_one]; exact separated hA (fun i hi => hd ⟨i,hi⟩) hx⟩
  have htwo (i : Bool) : (edge A).relIndex (A i) = 2 := by
    obtain ⟨a,ha,hna⟩ := hA.proper i
    refine Subgroup.relIndex_eq_two_iff_exists_notMem_and'.mpr
      ⟨a⁻¹, (A i).inv_mem ha, fun h => hna ((A (!i)).inv_mem_iff.mp (edge_le_side A (!i) h)), ?_⟩
    intro c hc
    have he {u : G} (hu : u ∈ A i) (hv : u ∈ A (!i)) : u ∈ edge A := by
      cases i
      · exact ⟨hv,hu⟩
      · exact ⟨hu,hv⟩
    by_cases hnc : c ∈ A (!i)
    · exact Or.inr (he hc hnc)
    · exact Or.inl (he ((A i).mul_mem ((A i).inv_mem ha) hc)
        (Classical.byContradiction fun h => big ⟨i,a,ha,hna,c,hc,hnc,h⟩))
  have step := Double.both_two hA (MonoidHom.id G) (fun y => ⟨y, rfl⟩)
    (fun i => by simpa only [Subgroup.map_id] using htwo i)
  simpa only [Subgroup.map_id] using step
end K196
