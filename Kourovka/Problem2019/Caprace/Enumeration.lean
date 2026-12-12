import Caprace.ExcTree
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic

/-! Finite search domains. No enumeration is evaluated. -/

namespace Caprace
open Finset
open scoped Classical
noncomputable section
namespace ExcTree

def forests : ℕ → Finset (List ExcTree)
  | 0 => {[]}
  | k+1 => insert [] ((univ ×ˢ forests k).image
        (fun (p : Bool × List ExcTree) => bstep p.1 :: p.2) ∪
      (univ ×ˢ (forests k ×ˢ forests k)).image
        (fun (p : Bool × List ExcTree × List ExcTree) => node p.1 p.2.1 :: p.2.2))

theorem mem_forests {k : ℕ} {l : List ExcTree} (h : (words l).length ≤ k) :
    l ∈ forests k := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp [forests]
    | cons t ts => cases t <;> simp at h
  | succ k ih =>
    cases l with
    | nil => simp [forests]
    | cons t ts =>
      rw [forests]
      apply mem_insert_of_mem
      cases t with
      | bstep r =>
        simp only [words_cons, word_bstep, List.length_append, List.length_cons,
          List.length_nil] at h
        exact mem_union_left _ (mem_image.mpr ⟨(r,ts), mem_product.mpr
          ⟨mem_univ _, ih (by dsimp only; omega)⟩, rfl⟩)
      | node s xs =>
        simp only [words_cons, word_node, List.length_append, List.length_cons,
          List.length_nil] at h
        exact mem_union_right _ (mem_image.mpr ⟨(s,xs,ts), mem_product.mpr
          ⟨mem_univ _, mem_product.mpr ⟨ih (by dsimp only; omega), ih (by dsimp only; omega)⟩⟩, rfl⟩)

def pool (R : ℕ) : Finset ExcTree :=
  ((univ ×ˢ forests R).image (fun (p : Bool × List ExcTree) => node p.1 p.2)).filter
    (fun t => t.word.length ≤ R)

theorem mem_pool_iff {t : ExcTree} {R : ℕ} :
    t ∈ pool R ↔ (∃ s xs, t = node s xs) ∧ t.word.length ≤ R := by
  rw [pool, mem_filter]
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨⟨s,xs⟩, _, rfl⟩ := mem_image.mp ht
    exact ⟨⟨s,xs,rfl⟩,h⟩
  · rintro ⟨⟨s,xs,rfl⟩,h⟩
    refine ⟨mem_image.mpr ⟨(s,xs), mem_product.mpr ⟨mem_univ _, mem_forests ?_⟩,rfl⟩,h⟩
    simp at h
    dsimp only; omega

theorem length_mem_words {l : List ExcTree} {t : ExcTree} (h : t ∈ l) :
    t.word.length ≤ (words l).length := by
  obtain ⟨as, bs, rfl⟩ := List.append_of_mem h
  simp only [words_append, words_cons, List.length_append]
  omega

theorem child_mem_pool {R : ℕ} {s u : Bool} {l xs : List ExcTree}
    (h : node s l ∈ pool R) (hu : node u xs ∈ l) :
    node u xs ∈ pool R := by
  refine mem_pool_iff.mpr ⟨⟨u,xs,rfl⟩, (length_mem_words hu).trans ?_⟩
  have hl := (mem_pool_iff.mp h).2
  simp at hl
  omega

theorem length_le_words (l : List ExcTree) : l.length ≤ (words l).length := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    cases t <;> simp only [words_cons, word_node, word_bstep, List.length_append,
      List.length_cons, List.length_nil] <;> omega

end ExcTree
end
end Caprace
