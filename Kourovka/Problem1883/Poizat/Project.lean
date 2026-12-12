import Poizat.Tests

open Filter Set
open scoped Classical

namespace Poizat

/-- The ultrafilter of a bounded finite block has a finite family of images
that tests all of its subblocks of cardinality at most r simultaneously. -/
theorem projects {G : Type*} (Q : Blocks G) (N r : ℕ)
    (hb : ∀ᶠ s in (Q : Filter (Finset G)), s.card ≤ N) :
    ∃ L : Set (Blocks G), L.Finite ∧
      (∀ U ∈ L, ∀ᶠ t in (U : Filter (Finset G)), t.card ≤ r) ∧
      ∀ P : Finset G → Prop, (∀ U ∈ L, ∀ᶠ t in (U : Filter (Finset G)), P t) →
        ∀ᶠ s in (Q : Filter (Finset G)), ∀ t ⊆ s, t.card ≤ r → P t := by
  let options (s : Finset G) := s.powerset.filter fun t => t.card ≤ r
  -- Pad the enumeration with empty subblocks after the last available index.
  let pick (i : Fin (2 ^ N)) (s : Finset G) : Finset G :=
    if h : i.val < (options s).card then
      ((options s).equivFin.symm ⟨i.val, h⟩).val
    else ∅
  have bound (i : Fin (2 ^ N)) (s : Finset G) : (pick i s).card ≤ r := by
    unfold pick
    split
    · next h =>
      exact (Finset.mem_filter.mp ((options s).equivFin.symm ⟨i.val, h⟩).property).2
    · simp
  have covers (s : Finset G) (hs : s.card ≤ N) (t : Finset G) (ht : t ⊆ s)
      (hr : t.card ≤ r) : ∃ i, pick i s = t := by
    have hc : (options s).card ≤ 2 ^ N := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide) hs
    let u : ↥(options s) := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht, hr⟩⟩
    let j := (options s).equivFin u
    refine ⟨Fin.castLE hc j, ?_⟩
    unfold pick
    rw [dite_eq_left (show (Fin.castLE hc j).val < (options s).card from j.isLt)]
    change ((options s).equivFin.symm ((options s).equivFin u)).val = t
    rw [Equiv.symm_apply_apply]
  let V (i : Fin (2 ^ N)) : Blocks G := Ultrafilter.map (pick i) Q
  refine ⟨Set.range V, Set.finite_range V, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    unfold V
    rw [Ultrafilter.coe_map, Filter.eventually_map]
    exact Eventually.of_forall (bound i)
  · intro P hP
    have hall : ∀ᶠ s in (Q : Filter (Finset G)), ∀ i, P (pick i s) := by
      apply Filter.eventually_all.mpr
      intro i
      have h := hP (V i) (Set.mem_range_self i)
      unfold V at h
      rwa [Ultrafilter.coe_map, Filter.eventually_map] at h
    filter_upwards [hb, hall] with s hs h
    intro t ht hr
    obtain ⟨i, rfl⟩ := covers s hs t ht hr
    exact h i

end Poizat
