import Mathlib

open Set Filter Topology

namespace Kourovka1349

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

omit [IsTopologicalGroup G] [T2Space G] in
/-- A finite family of Boolean tests cannot represent all germs at the identity.
Otherwise each converging ultrafilter would be determined by its decisions on this
finite family, since every neighborhood of the identity belongs to it. -/
theorem exists_test
    (h : {p : Ultrafilter G | (p : Filter G) ≤ Filter.cofinite ∧
      (p : Filter G) ≤ 𝓝 (1 : G)}.Infinite)
    (s : Set (G → Bool)) (hs : s.Finite) :
    ∃ f : G → Bool, ∀ g ∈ s, ∀ U ∈ 𝓝 (1 : G), ∃ y ∈ U, f y ≠ g y := by
  classical
  by_contra! hcover
  let := hs.fintype
  let code (p : Ultrafilter G) : Set s := {g | {x | g.val x = true} ∈ (p : Filter G)}
  apply h
  refine Set.Finite.of_injOn (f := code) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  intro p hp q hq heq
  apply Ultrafilter.eq_of_le
  intro A hA
  obtain ⟨g, hg, U, hU, hagree⟩ := hcover (fun x => decide (x ∈ A))
  have hqU : U ∈ (q : Filter G) := hq.2 hU
  have hpU : U ∈ (p : Filter G) := hp.2 hU
  have htest : (⟨g, hg⟩ : s) ∈ code q := by
    change {x | g x = true} ∈ (q : Filter G)
    refine Filter.mem_of_superset (Filter.inter_mem hqU hA) ?_
    rintro x ⟨hxU, hxA⟩
    exact (hagree x hxU).symm.trans (decide_eq_true hxA)
  rw [← heq] at htest
  change {x | g x = true} ∈ (p : Filter G) at htest
  refine Filter.mem_of_superset (Filter.inter_mem hpU htest) ?_
  rintro x ⟨hxU, hxg⟩
  exact of_decide_eq_true ((hagree x hxU).trans hxg)

end Kourovka1349
