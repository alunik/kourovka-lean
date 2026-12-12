import Tolstykh.Core
import Mathlib.Data.Set.Countable

set_option autoImplicit false
noncomputable section

namespace Tolstykh
open Cardinal
universe u

variable {X : Type u} [Infinite X]

/-- At least one cardinal in an uncountable family bounds infinitely many entries.
Otherwise the lower sections of any countably infinite subfamily cover the index set. -/
private theorem infiniteLower (h : ¬ Countable X) (c : X → Cardinal.{u}) :
    ∃ j, {i | c i ≤ c j}.Infinite := by
  classical
  by_contra hn
  have hf : ∀ j, {i | c i ≤ c j}.Finite := by
    intro j
    by_contra hfj
    exact hn ⟨j, hfj⟩
  let f := Infinite.natEmbedding X
  apply h
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion (fun n => (hf (f n)).countable)).mono
  intro x _
  by_contra hx
  apply Set.infinite_range_of_injective f.injective
  apply (hf x).subset
  rintro _ ⟨n, rfl⟩
  change c (f n) ≤ c x
  exact le_of_not_ge fun he => hx (Set.mem_iUnion.mpr ⟨n, he⟩)

/-- Some block is missed by a full-sized set of supports. The countable subcover
has a common bound, so this also works when the cardinal has cofinality ω. -/
private theorem missedBlock (h : ¬ Countable X) (S : X → Finset X) (b : X → X) :
    ∃ j, Nonempty (X ↪ {x // ∀ y ∈ S x, b y ≠ j}) := by
  classical
  let A : X → Set X := fun i => {x | ∀ y ∈ S x, b y ≠ i}
  obtain ⟨j, hj⟩ := infiniteLower h (fun i => #(A i))
  obtain ⟨T, hT, hcnt, hinf⟩ := hj.exists_subset_countable_infinite
  have hcover : (⋃ i ∈ T, A i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, hi, hni⟩ := hinf.exists_notMem_finset ((S x).image b)
    apply Set.mem_biUnion hi
    exact fun y hy he => hni (Finset.mem_image.mpr ⟨y, hy, he⟩)
  have hbound : #X ≤ ℵ₀ * #(A j) := by
    have hu := Cardinal.mk_biUnion_le A T
    rw [hcover, Cardinal.mk_univ] at hu
    exact hu.trans (mul_le_mul' (Cardinal.le_aleph0_iff_set_countable.mpr hcnt)
      (ciSup_le' (fun i => hT i.property)))
  have hX : ℵ₀ < #X := lt_of_not_ge fun hle => h (Cardinal.mk_le_aleph0_iff.mp hle)
  rw [Cardinal.mul_eq_max' (hX.le.trans hbound)] at hbound
  exact ⟨j, (le_max_iff.mp hbound).resolve_left hX.not_ge⟩

theorem bigChoice (h : ¬ Countable X) (S : X → Finset X) :
    ∃ u : X ↪ X, Nonempty (X ↪ {x // x ∉ Set.range u}) ∧
      Nonempty (X ↪ {x // ∀ y ∈ S x, u y = y}) := by
  classical
  obtain ⟨e⟩ : Nonempty (X ≃ X × X) := Cardinal.eq.mp (by simp)
  obtain ⟨tag⟩ : Nonempty ((X ⊕ X) ≃ X) := Cardinal.eq.mp (by simp)
  obtain ⟨j, ⟨a⟩⟩ := missedBlock h S (fun x => (e x).1)
  let shift : X × X → X × X := fun p =>
    (p.1, if p.1 = j then tag (Sum.inl p.2) else p.2)
  have hinj : Function.Injective shift := by
    rintro ⟨i, x⟩ ⟨k, y⟩ he
    have hik : i = k := congrArg Prod.fst he
    subst k
    have hxy := congrArg Prod.snd he
    by_cases hi : i = j <;> simp [shift, hi] at hxy <;> rw [hxy]
  let v : X ↪ X :=
    ⟨fun x => e.symm (shift (e x)), e.symm.injective.comp (hinj.comp e.injective)⟩
  have hmiss : ∀ x, e.symm (j, tag (Sum.inr x)) ∉ Set.range v := by
    rintro x ⟨y, he⟩
    have hp : shift (e y) = (j, tag (Sum.inr x)) := e.symm.injective he
    have hy : (e y).1 = j := congrArg Prod.fst hp
    have hs := congrArg Prod.snd hp
    simp [shift, hy] at hs
  have hfix : ∀ x, ∀ y ∈ S (a x).val, v y = y := by
    intro x y hy
    have hm := (a x).property y hy
    change e.symm (shift (e y)) = y
    simp [shift, hm]
  refine ⟨v, ⟨⟨fun x => ⟨_, hmiss x⟩, ?_⟩⟩, ⟨⟨fun x => ⟨_, hfix x⟩, ?_⟩⟩⟩
  · intro x y he
    exact Sum.inr.inj (tag.injective (congrArg Prod.snd
      (e.symm.injective (congrArg Subtype.val he))))
  · intro x y he
    have hv := congrArg Subtype.val he
    exact a.injective (Subtype.ext hv)

end Tolstykh
