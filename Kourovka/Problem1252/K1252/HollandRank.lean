import K1252.Basic

/-!
A split system cannot decrease the number of variables.

In a total order every lattice operation chooses an argument, so the projection of
any term under a group homomorphism to a rational vector space lies in the span
of the projected inputs. Take the standard basis in a lexicographic direct sum to
bound the number of input variables. The same argument applies to the reverse
identity at one tuple of free generators with a bi-order.
-/

set_option autoImplicit false
noncomputable section
namespace K1252

open Submodule

namespace Holland

lemma term_mem {G ι κ : Type} [Group G] [LinearOrder G]
    (φ : G →* Multiplicative (κ →₀ ℚ)) (x : ι → G) (t : Term ι) :
    (φ (t.eval x)).toAdd ∈ span ℚ (Set.range (fun i => (φ (x i)).toAdd)) := by
  induction t with
  | var i => exact subset_span ⟨i, rfl⟩
  | one =>
    rw [Term.eval, map_one]
    exact zero_mem _
  | mul a b ha hb =>
    rw [Term.eval, map_mul, toAdd_mul]
    exact add_mem ha hb
  | inv a ha =>
    rw [Term.eval, map_inv, toAdd_inv]
    exact neg_mem ha
  | sup a b ha hb =>
    rw [Term.eval]
    rcases le_total (a.eval x) (b.eval x) with h | h
    · rw [sup_eq_right.mpr h]
      exact hb
    · rw [sup_eq_left.mpr h]
      exact ha
  | inf a b ha hb =>
    rw [Term.eval]
    rcases le_total (a.eval x) (b.eval x) with h | h
    · rw [inf_eq_left.mpr h]
      exact ha
    · rw [inf_eq_right.mpr h]
      exact hb

abbrev space (ι : Type) := Multiplicative (Lex (ι →₀ ℚ))

def coords (ι : Type) : space ι →* Multiplicative (ι →₀ ℚ) where
  toFun x := Multiplicative.ofAdd (ofLex x.toAdd)
  map_one' := rfl
  map_mul' _ _ := rfl

end Holland

/-- Recovering all standard basis vectors at a single tuple in a linearly ordered
group gives the corresponding inequality of cardinalities. -/
theorem cardinal_le_of_recover {ι κ G : Type} [Group G] [LinearOrder G]
    (T : κ → Term ι) (x : ι → G) (φ : G →* Multiplicative (κ →₀ ℚ))
    (he : ∀ j, (φ (run T x j)).toAdd = Finsupp.single j 1) :
    Cardinal.mk κ ≤ Cardinal.mk ι := by
  let y := fun i => (φ (x i)).toAdd
  have hspan : span ℚ (Set.range y) = ⊤ := by
    let b : Module.Basis κ ℚ (κ →₀ ℚ) := Finsupp.basisSingleOne
    apply top_unique
    rw [← b.span_eq]
    refine span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    change Finsupp.single j (1 : ℚ) ∈ span ℚ (Set.range y)
    rw [← he j]
    exact Holland.term_mem φ x (T j)
  have hr := rank_span_le (R := ℚ) (Set.range y)
  rw [hspan, rank_top, rank_finsupp_self'] at hr
  exact hr.trans Cardinal.mk_range_le

theorem Split.cardinal_le {ι κ : Type} {T : κ → Term ι} {S : ι → Term κ}
    (h : Split T S) : Cardinal.mk ι ≤ Cardinal.mk κ := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let x : ι → Holland.space ι := fun i =>
    Multiplicative.ofAdd (toLex (Finsupp.single i (1 : ℚ)))
  apply cardinal_le_of_recover S (run T x) (Holland.coords ι)
  intro i
  rw [h x]
  rfl

end K1252

#print axioms K1252.Split.cardinal_le
#print axioms K1252.cardinal_le_of_recover
