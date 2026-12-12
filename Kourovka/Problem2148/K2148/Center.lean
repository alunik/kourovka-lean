import K2148.Limit
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! Free pairs are detected after factoring out a central kernel. -/

namespace K2148

/-- A nontrivial reduced word fails to commute with the other generator.
Right multiplication leaves the index of its first letter unchanged, whereas
left multiplication by this generator moves that letter one position to the right. -/
theorem noncentral {w : FreeGroup Bool} (h : w ≠ 1) : ∃ v, w * v ≠ v * w := by
  have hw : w.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp h
  obtain ⟨b, t, ht⟩ := List.exists_cons_of_ne_nil hw
  have hb : b ∈ w.toWord := by simp [ht]
  have hne : b.1 ≠ !b.1 := by cases b.1 <;> decide
  have hh : w.toWord.head? ≠ some (!b.1, false) := by
    rw [ht, List.head?_cons]
    intro he
    exact hne (congrArg Prod.fst (Option.some.inj he))
  refine ⟨FreeGroup.of (!b.1), ?_⟩
  intro he
  have hi := congrArg (fun x : FreeGroup Bool => x.toWord.idxOf b) he
  rw [FreeGroup.idxOf_toWord_mul_of_eq w hne hb,
    FreeGroup.idxOf_toWord_of_mul_eq w hne, ite_eq_right hh] at hi
  exact (Nat.ne_of_lt (Nat.lt_succ_self _)) hi

variable {E G : Type} [Group E] [Group G]

/-- A nontrivial word whose image is central yields a nontrivial relation. -/
theorem relation_of_central (f : FreeGroup Bool →* E) {w : FreeGroup Bool} (hw : w ≠ 1)
    (hc : ∀ y, y * f w = f w * y) : ∃ v, v ≠ 1 ∧ f v = 1 := by
  obtain ⟨v, hv⟩ := noncentral hw
  refine ⟨(w * v) / (v * w), mt div_eq_one.mp hv, ?_⟩
  rw [map_div, map_mul, map_mul, hc (f v), div_eq_one]

/-- A free subgroup of rank two would map injectively through any homomorphism
with central kernel, so the absence of free pairs passes to central extensions. -/
theorem no_free_of_central (p : E →* G) (hc : ∀ x, p x = 1 → ∀ y, y * x = x * y)
    (h : ∀ f : FreeGroup Bool →* G, ¬ Function.Injective f) :
    ∀ f : FreeGroup Bool →* E, ¬ Function.Injective f := by
  intro f hf
  apply h (p.comp f)
  apply (injective_iff_map_eq_one _).mpr
  intro w hw
  by_contra hne
  obtain ⟨v, hv, he⟩ := relation_of_central f hne (hc (f w) hw)
  exact hv (hf (he.trans (map_one f).symm))

end K2148
