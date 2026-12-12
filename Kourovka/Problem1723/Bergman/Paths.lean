import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Set.Countable

/-! Permutations supported on pairwise almost disjoint sets give countable
orbits on free ultrafilters, even after adjoining countably many generators. -/

namespace Bergman

open Set

private def IsFree {X : Type} (V : Ultrafilter X) : Prop :=
  ∀ s ∈ V, (s : Set X).Infinite

private theorem IsFree.map {X : Type} {V : Ultrafilter X} (hV : IsFree V)
    (w : Equiv.Perm X) : IsFree (V.map w) := by
  intro s hs hf
  exact hV (w ⁻¹' s) (Ultrafilter.mem_map.mp hs) (hf.preimage w.injective.injOn)

private theorem fixes_ultrafilter {X : Type} (V : Ultrafilter X) (w : Equiv.Perm X)
    (B : Set X) (hB : B ∉ V) (hs : ∀ x, x ∉ B → w x = x) :
    V.map w = V := by
  calc
    V.map w = V.map id := by
      apply Ultrafilter.coe_injective
      rw [Ultrafilter.coe_map, Ultrafilter.coe_map]
      apply Filter.map_congr
      exact Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hB)
        (fun x hx => hs x hx)
    _ = V := V.map_id

private theorem path_images_countable {X I : Type} (B : I → Set X)
    (g : I → Equiv.Perm X) (had : ∀ i j, i ≠ j → (B i ∩ B j).Finite)
    (hs : ∀ i x, x ∉ B i → g i x = x)
    (F : Set (Equiv.Perm X)) (hF : F.Countable)
    (V : Ultrafilter X) (hV : IsFree V) :
    ((fun w : Equiv.Perm X => V.map w) '' (Set.range g ∪ F)).Countable := by
  have ha : {i | B i ∈ V}.Subsingleton := by
    intro i hi j hj
    by_contra hij
    exact hV (B i ∩ B j) (Filter.inter_mem hi hj) (had i j hij)
  refine (((Set.countable_singleton V).union
    (ha.countable.image fun i => V.map (g i))).union
    (hF.image fun w => V.map w)).mono ?_
  rintro _ ⟨w, (⟨i, rfl⟩ | hw), rfl⟩
  · by_cases hi : B i ∈ V
    · exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inl (fixes_ultrafilter V (g i) (B i) hi (hs i)))
  · exact Or.inr ⟨w, hw, rfl⟩

theorem paths_proper {X I : Type} [Countable X] [Infinite X]
    (B : I → Set X) (g : I → Equiv.Perm X)
    (had : ∀ i j, i ≠ j → (B i ∩ B j).Finite)
    (hs : ∀ i x, x ∉ B i → g i x = x)
    (U : Ultrafilter X) (hU : ∀ s ∈ U, (s : Set X).Infinite)
    (horb : ¬ (Set.range (fun w : Equiv.Perm X => U.map w)).Countable)
    (F : Set (Equiv.Perm X)) (hF : F.Countable) :
    Subgroup.closure (Set.range g ∪ F) ≠ ⊤ := by
  let S := Set.range g ∪ F
  let T := Set.range (fun i => (g i)⁻¹) ∪ (fun w : Equiv.Perm X => w⁻¹) '' F
  have hinv : ∀ i x, x ∉ B i → (g i)⁻¹ x = x := by
    intro i x hx
    apply (g i).injective
    change g i ((g i).symm x) = g i x
    rw [(g i).apply_symm_apply, hs i x hx]
  let jump (V : Ultrafilter X) := (fun w : Equiv.Perm X => V.map w) '' (S ∪ T)
  have jump_small (V : Ultrafilter X) (hV : IsFree V) : (jump V).Countable := by
    unfold jump
    rw [Set.image_union]
    exact (path_images_countable B g had hs F hF V hV).union
      (path_images_countable B _ had hinv _ (hF.image _) V hV)
  let step (D : Set (Ultrafilter X)) := ⋃ V ∈ D ∩ {V | IsFree V}, jump V
  let R : ℕ → Set (Ultrafilter X) := Nat.rec {U} (fun _ D => step D)
  have small : ∀ n, (R n).Countable := by
    intro n
    induction n with
    | zero => exact Set.countable_singleton U
    | succ n ih =>
      exact (ih.mono (Set.inter_subset_left (t := {V | IsFree V}))).biUnion
        (fun V hV => jump_small V hV.2)
  have extend (w y : Equiv.Perm X) (hw : w ∈ S ∪ T)
      (hy : U.map y ∈ ⋃ n, R n) : U.map (w * y) ∈ ⋃ n, R n := by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    change U.map (w * y) ∈ step (R n)
    refine Set.mem_biUnion ⟨hn, IsFree.map hU y⟩ ?_
    exact ⟨w, hw, U.map_map y w⟩
  intro htop
  apply horb
  refine (Set.countable_iUnion small).mono ?_
  rintro _ ⟨w, rfl⟩
  have hw : w ∈ Subgroup.closure S := by
    rw [show Subgroup.closure S = ⊤ from htop]
    trivial
  induction hw using Subgroup.closure_induction_left with
  | one =>
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    exact U.map_id
  | mul_left x hx y _ ih => exact extend x y (Or.inl hx) ih
  | inv_mul_cancel x hx y _ ih =>
    apply extend _ _ (Or.inr _) ih
    rcases hx with ⟨i, rfl⟩ | hx
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩

end Bergman
