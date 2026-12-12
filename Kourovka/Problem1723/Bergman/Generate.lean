import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Basic.Denumerable
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Set
/-! Three conjugates of the permutations supported on an infinite coinfinite set suffice. -/

namespace Bergman

open Equiv

variable {X : Type}

private theorem thirdPart (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  revert i j
  decide

private theorem threeParts [Countable X] [Infinite X] :
    ∃ c : X → Fin 3, ∀ i, {x | c x = i}.Infinite := by
  let e : Fin 3 × ℕ ≃ X := Classical.choice inferInstance
  refine ⟨fun x => (e.symm x).1, fun i => ?_⟩
  have hinj : Function.Injective (fun n : ℕ => e (i, n)) := by
    intro n m h
    exact congrArg Prod.snd (e.injective h)
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n, rfl⟩
  change (e.symm (e (i, n))).1 = i
  rw [e.symm_apply_apply]

private theorem movePart [Countable X] (A B : Set X) (hA : A.Infinite) (hAc : Aᶜ.Infinite)
    (hB : B.Infinite) (hBc : Bᶜ.Infinite) :
    ∃ v : Perm X, ∀ x, x ∈ A → v x ∈ B := by
  classical
  let : Infinite A := Set.infinite_coe_iff.mpr hA
  let : Infinite (Aᶜ : Set X) := Set.infinite_coe_iff.mpr hAc
  let : Infinite B := Set.infinite_coe_iff.mpr hB
  let : Infinite (Bᶜ : Set X) := Set.infinite_coe_iff.mpr hBc
  let e : A ≃ B := Classical.choice inferInstance
  let f : (Aᶜ : Set X) ≃ (Bᶜ : Set X) := Classical.choice inferInstance
  refine ⟨Equiv.subtypeCongr (p := (· ∈ A)) (q := (· ∈ B)) e f, ?_⟩
  intro x hx
  simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx]
  exact (e ⟨x, hx⟩).property

/-- Swap the points of a set with their distinct partners outside it. -/
private theorem swapPartners {U : Set X} (f : U → X) (hf : Function.Injective f)
    (hne : ∀ x, f x ∉ U) :
    ∃ p : Perm X, (∀ x : U, p x = f x) ∧ ∀ x, x ∉ U → x ∉ Set.range f → p x = x := by
  classical
  let e := Equiv.ofInjective f hf
  let g (x : X) := if hx : x ∈ U then f ⟨x, hx⟩ else
    if hy : x ∈ Set.range f then (e.symm ⟨x, hy⟩).val else x
  have h₁ (x : U) : g x = f x := by simp [g, x.property]
  have h₂ (x : U) : g (f x) = x := by
    simp only [g, dite_eq_right (hne x), dite_eq_left (Set.mem_range_self x)]
    exact congrArg Subtype.val (e.symm_apply_apply x)
  have h₃ (x : X) (hx : x ∉ U) (hy : x ∉ Set.range f) : g x = x := by
    simp only [g, dite_eq_right hx, dite_eq_right hy]
  have hg : Function.Involutive g := by
    intro x
    by_cases hx : x ∈ U
    · rw [show g x = f ⟨x, hx⟩ from h₁ ⟨x, hx⟩, h₂]
    by_cases hy : x ∈ Set.range f
    · obtain ⟨z, rfl⟩ := hy
      rw [h₂, h₁]
    · rw [h₃ x hx hy, h₃ x hx hy]
  exact ⟨hg.toPerm g, h₁, h₃⟩

/-- An injection from one part into another extends to a permutation fixing a third part. -/
private theorem extendAcrossParts (c : X → Fin 3) (J : Subgroup (Perm X))
    (hfix : ∀ i (p : Perm X), (∀ x, c x = i → p x = x) → p ∈ J)
    {i j : Fin 3} (hne : i ≠ j) (f : {x // c x = i} → X) (hf : Function.Injective f)
    (hc : ∀ x, c (f x) = j) :
    ∃ p : Perm X, p ∈ J ∧ ∀ x : {x // c x = i}, p x = f x := by
  obtain ⟨p, hp, hp'⟩ := swapPartners (U := {x | c x = i}) f hf
    (fun x h => hne ((Eq.symm h).trans (hc x)))
  obtain ⟨r, hri, hrj⟩ := thirdPart i j
  refine ⟨p, hfix r p ?_, hp⟩
  intro x hx
  apply hp'
  · exact fun h => hri (hx.symm.trans h)
  · rintro ⟨y, rfl⟩
    exact hrj (hx.symm.trans (hc y))

private theorem generateByParts [Countable X] (c : X → Fin 3)
    (hparts : ∀ i, {x | c x = i}.Infinite) (J : Subgroup (Perm X))
    (hfix : ∀ i (p : Perm X), (∀ x, c x = i → p x = x) → p ∈ J) :
    J = ⊤ := by
  apply J.eq_top_iff'.mpr
  intro s
  let Z := {x : X | c x = 0}
  let : Infinite Z := Set.infinite_coe_iff.mpr (hparts 0)
  let t : Z → Fin 3 := fun x => c (s x)
  obtain ⟨j, hj⟩ := Finite.exists_infinite_fiber t
  obtain ⟨k, hk0, hkj⟩ := thirdPart 0 j
  let U := {x : X | c x = k}
  let : Infinite U := Set.infinite_coe_iff.mpr (hparts k)
  let : Infinite (t ⁻¹' {j}) := hj
  let b : U ≃ (t ⁻¹' {j}) := Classical.choice inferInstance
  let f : U → X := fun x => (b x).val.val
  have hf : Function.Injective f := by
    intro x y h
    exact b.injective (Subtype.ext (Subtype.ext h))
  obtain ⟨a, ha, hax⟩ := extendAcrossParts c J hfix hk0 f hf (fun x => (b x).val.property)
  obtain ⟨d, hd, hdx⟩ := extendAcrossParts c J hfix hkj (s ∘ f)
    (s.injective.comp hf) (fun x => (b x).property)
  -- The permutation d⁻¹ s a fixes every point of the k-th part.
  apply (J.mul_mem_cancel_left (J.inv_mem hd)).mp
  apply (J.mul_mem_cancel_right ha).mp
  apply hfix k
  intro x hx
  have he : s (a x) = d x :=
    (congrArg s (hax ⟨x, hx⟩)).trans (hdx ⟨x, hx⟩).symm
  rw [Perm.mul_apply, Perm.mul_apply, he]
  exact d.symm_apply_apply x

/-- The permutations supported on an infinite coinfinite set, together with
three fixed permutations, generate the full symmetric group. -/
theorem generate [Countable X] [Infinite X] (A : Set X) (hA : A.Infinite) (hc : Aᶜ.Infinite) :
    ∃ L : Set (Perm X), L.Finite ∧ ∀ J : Subgroup (Perm X), L ⊆ J →
      (∀ p : Perm X, (∀ x, x ∉ A → p x = x) → p ∈ J) → J = ⊤ := by
  obtain ⟨c, hparts⟩ := threeParts (X := X)
  have links (i : Fin 3) : ∃ v : Perm X, ∀ x, x ∉ A → c (v x) = i := by
    apply movePart Aᶜ {x | c x = i} hc (by simpa using hA) (hparts i)
    obtain ⟨j, hji, _⟩ := thirdPart i i
    apply (hparts j).mono
    exact fun x hx hy => hji ((Eq.symm hx).trans hy)
  choose v hv using links
  refine ⟨Set.range v, ?_, ?_⟩
  · simpa only [Set.image_univ] using (Set.finite_univ.image v)
  intro J hL hA'
  apply generateByParts c hparts
  intro i p hp
  have hi : v i ∈ J := hL (Set.mem_range_self i)
  apply (J.mul_mem_cancel_left (J.inv_mem hi)).mp
  apply (J.mul_mem_cancel_right hi).mp
  apply hA'
  intro x hx
  rw [Perm.mul_apply, Perm.mul_apply, hp _ (hv i x hx)]
  exact (v i).symm_apply_apply x

end Bergman

