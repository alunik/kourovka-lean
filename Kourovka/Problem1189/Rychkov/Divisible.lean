import Rychkov.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.SetTheory.Cardinal.Arithmetic

set_option autoImplicit false

namespace Rychkov

universe u
variable {I D : Type u} [AddCommGroup D]

private theorem baer_of_roots (hd : RootClosed D) : Module.Baer ℤ D := by
  let : DivisibleBy D ℕ := divisibleByOfSMulRightSurj D ℕ (fun {n} => hd n)
  let : DivisibleBy D ℤ := AddGroup.divisibleByIntOfDivisibleByNat D
  exact Module.Baer.of_divisible D

/-- A map from a subgroup into a divisible abelian group extends to the ambient group. -/
theorem extend_hom {P : Type u} [AddCommGroup P] (hd : RootClosed D)
    (S : AddSubgroup P) (f : S →+ D) :
    ∃ g : P →+ D, ∀ x : S, g x = f x := by
  obtain ⟨g, hg⟩ := (baer_of_roots hd).extension_property_addMonoidHom
    S.subtype Subtype.val_injective f
  exact ⟨g, fun x => DFunLike.congr_fun hg x⟩

variable [Infinite I]

/-- Separate one label from all the other labels in a finite family by a finite
set of coordinates, taking one witness of inequality for each other label. -/
private theorem finite_separation {X : Type u} (e : X ↪ Set I) (s : Finset X) (x : X) :
    ∃ F : Finset I, ∀ y ∈ s, (∀ i ∈ F, i ∈ e y ↔ i ∈ e x) → y = x := by
  classical
  have h (y : X) : ∃ i : I, (i ∈ e y ↔ i ∈ e x) → y = x := by
    by_cases hy : y = x
    · exact ⟨Classical.arbitrary I, fun _ => hy⟩
    by_contra hn
    apply hy
    apply e.injective
    apply Set.ext
    intro i
    by_contra hne
    exact hn ⟨i, fun hi => (hne hi).elim⟩
  let p (y : X) := Classical.choose (h y)
  exact ⟨s.image p, fun y hy he => Classical.choose_spec (h y)
    (he (p y) (Finset.mem_image_of_mem p hy))⟩

/-- Realize a free family indexed by any collection of distinct subsets of I. -/
private theorem free_input {X : Type u} (e : X ↪ Set I) :
    ∃ j : (X →₀ ℤ) →+ (I → ℤ), Function.Injective j := by
  classical
  have hc : Cardinal.mk (Finset I × Finset I) = Cardinal.mk I := by
    simp [Cardinal.mk_prod]
  obtain ⟨c⟩ := Cardinal.eq.mp hc.symm
  let v (x : X) (i : I) : ℤ :=
    if (c i).1.filter (fun a => a ∈ e x) = (c i).2 then 1 else 0
  let j := (Finsupp.linearCombination ℤ v).toAddMonoidHom
  refine ⟨j, (injective_iff_map_eq_zero j).mpr ?_⟩
  intro z hz
  apply Finsupp.ext
  intro x
  by_cases hx : x ∈ z.support
  · obtain ⟨F, hF⟩ := finite_separation e z.support x
    let i := c.symm (F, F.filter (fun a => a ∈ e x))
    have hv : v x i = 1 := by simp [v, i]
    have hw (y : X) (hy : y ∈ z.support) (hne : y ≠ x) : v y i = 0 := by
      have hdiff : F.filter (fun a => a ∈ e y) ≠ F.filter (fun a => a ∈ e x) := by
        intro he
        apply hne
        apply hF y hy
        intro a ha
        have ht := congrArg (fun t : Finset I => a ∈ t) he
        simpa [ha] using ht
      simp [v, i, hdiff]
    have hzi := congrFun hz i
    change (Finsupp.linearCombination ℤ v z) i = 0 at hzi
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      Finset.sum_eq_single_of_mem x hx] at hzi
    · simpa [Pi.smul_apply, hv] using hzi
    · intro y hy hne
      rw [Pi.smul_apply, hw y hy hne, smul_zero]
  · simpa using hx

/-- A divisible group of size at most the size of the power set is an image of
the full product. Extend the assignment of the independent vectors to their labels. -/
theorem divisible_image (hd : RootClosed D) (hsize : Nonempty (D ↪ Set I)) :
    ∃ f : (I → ℤ) →+ D, Function.Surjective f := by
  obtain ⟨e⟩ := hsize
  obtain ⟨j, hj⟩ := free_input e
  let f := (Finsupp.linearCombination ℤ (id : D → D)).toAddMonoidHom
  obtain ⟨g, hg⟩ := (baer_of_roots hd).extension_property_addMonoidHom j hj f
  refine ⟨g, fun d => ⟨j (Finsupp.single d 1), ?_⟩⟩
  change (g.comp j) (Finsupp.single d 1) = d
  rw [hg]
  change Finsupp.linearCombination ℤ (id : D → D) (Finsupp.single d 1) = d
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

end Rychkov
