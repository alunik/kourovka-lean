import K126.Lift
import K126.Vector

/-! Assembling the additive corner coordinates on the moving power subgroup. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K126.Detector

variable {G : Type} [Group G] {π : F →* G} (d : Detector π)

private theorem coordinate (O : Finset G) :
    ∃ C : F → k,
    (∀ {r t}, r ∈ R → t ∈ R → C (r * t) = C r + C t) ∧
    (∀ w, concrete.σ w ≠ 1 →
     C (w ^ 343) = if O.card = 7 then ∏ h ∈ O, d.d (w ^ 49) h else 0) := by
  by_cases h : O.card = 7
  · let e : Fin 7 ≃ ↥O := (Finset.equivFinOfCardEq h).symm
    obtain ⟨C, hm, hp⟩ := d.top (fun i => (e i).val)
    refine ⟨C, hm, ?_⟩
    intro w hw
    rw [hp w hw, ite_eq_left h]
    exact (e.prod_comp (fun h => d.d (w ^ 49) h.val)).trans (Finset.prod_coe_sort O _)
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intros; exact (zero_add _).symm
    · intros; exact (ite_eq_right h).symm

/-- A generator contributes only on subsets of its finite lamp support.
Taking products and inverses preserves this finite-support property. -/
private theorem coordinate_finite (C : Finset G → F → k)
    (hm : ∀ O, ∀ {x y}, x ∈ R → y ∈ R → C O (x * y) = C O x + C O y)
    (hp : ∀ O, ∀ w, concrete.σ w ≠ 1 →
     C O (w ^ 343) = if O.card = 7 then ∏ h ∈ O, d.d (w ^ 49) h else 0)
    {r : F} (hr : r ∈ R) : (Function.support (fun O => C O r)).Finite := by
  have h1 (O) : C O 1 = 0 := by
    have he := hm O R.one_mem R.one_mem
    rw [one_mul] at he
    exact add_eq_left.mp he.symm
  refine Subgroup.closure_induction
    (p := fun x _ => (Function.support (fun O => C O x)).Finite) ?_ ?_ ?_ ?_ hr
  · intro x hx
    obtain ⟨w, hw, he⟩ := hx
    rw [he]
    apply (d.finite (w ^ 49)).toFinset.powerset.finite_toSet.subset
    intro O hO
    change C O (w ^ 343) ≠ 0 at hO
    rw [hp O w hw] at hO
    apply Finset.mem_powerset.mpr
    intro i hi
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    intro h
    apply hO
    rw [Finset.prod_eq_zero hi h, ite_self]
  · apply Set.finite_empty.subset
    intro O hO
    exact (hO (h1 O)).elim
  · intro x y hx hy hfx hfy
    have eq : (fun O => C O (x * y)) = fun O => C O x + C O y := by
      funext O
      exact hm O hx hy
    rw [eq]
    exact (hfx.union hfy).subset (Function.support_add _ _)
  · intro x hx hfx
    apply hfx.subset
    intro O hO
    change C O x ≠ 0
    intro h
    have he := hm O (R.inv_mem hx) hx
    rw [inv_mul_cancel, h1, h, add_zero] at he
    exact hO he.symm

/-- Assemble all the separately additive corner maps by weighting their
values and summing over the unordered seven-element subsets. -/
theorem assemble (weight : Finset G → k → k)
    (eval : ∀ (w : F), concrete.σ w ≠ 1 → ∀ j : k,
      (∑ᶠ O : Finset G, if O.card = 7 then
        (∏ h ∈ O, d.d (w ^ 49) h) * weight O j else 0) = (concrete.σ w).toAdd * vec w j) :
    ∃ φ : F → V,
      (∀ {x y}, x ∈ R → y ∈ R → φ (x * y) = φ x + φ y) ∧
      (∀ w, concrete.σ w ≠ 1 → φ (w ^ 343) = (concrete.σ w).toAdd • vec w) := by
  choose C hm hp using d.coordinate
  have hwgt {r : F} (hr : r ∈ R) (j : k) :
      Function.HasFiniteSupport (fun O => C O r * weight O j) := by
    apply (d.coordinate_finite C hm hp hr).subset
    intro O hO
    change C O r ≠ 0
    intro h
    apply hO
    change C O r * weight O j = 0
    rw [h, zero_mul]
  refine ⟨fun r j => ∑ᶠ O : Finset G, C O r * weight O j, ?_, ?_⟩
  · intro x y hx hy
    funext j
    rw [Pi.add_apply, ← finsum_add_distrib (hwgt hx j) (hwgt hy j)]
    apply finsum_congr
    intro O
    rw [hm O hx hy, add_mul]
  · intro w hw
    funext j
    rw [Pi.smul_apply, smul_eq_mul, ← eval w hw j]
    apply finsum_congr
    intro O
    rw [hp O w hw]
    split <;> simp

end K126.Detector
