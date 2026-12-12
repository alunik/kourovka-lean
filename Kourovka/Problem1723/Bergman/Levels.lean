import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Basic.Denumerable
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Equiv.Prod

/-! The finite-orbit obstruction to generation with a countable supplement. -/

set_option autoImplicit false

namespace Bergman

open Equiv

variable {X : Type} [Countable X] [Infinite X]

/-- Put one diagonal swap in each row of a copy of ℕ × ℕ. -/
private theorem avoid_finite_images {I : Type} [Countable I] [Nonempty I]
    (T : I → X → Set X) (hT : ∀ i x, (T i x).Finite) :
    ∃ g : Perm X, ∀ i, ¬ ∀ x, g x ∈ T i x := by
  let e : ℕ × ℕ ≃ X := Classical.choice inferInstance
  obtain ⟨u, hu⟩ := exists_surjective_nat I
  have hex : ∀ n : ℕ, ∃ m : ℕ, e (n, m) ∉ T (u n) (e (n, 0)) := by
    intro n
    have hi : Function.Injective (fun m : ℕ => e (n, m)) :=
      fun _ _ h => congrArg Prod.snd (e.injective h)
    exact ((hT (u n) (e (n, 0))).preimage hi.injOn).exists_notMem
  obtain ⟨m, hm⟩ := Classical.skolem.mp hex
  let g : Perm X := e.symm.trans ((prodCongrRight fun n => swap 0 (m n)).trans e)
  refine ⟨g, fun i hi => ?_⟩
  obtain ⟨n, rfl⟩ := hu i
  apply hm n
  simpa [g] using hi (e (n, 0))

/-- A subgroup with finite point orbits stays proper after any countable supplement. -/
theorem levels_proper (K : Subgroup (Perm X))
    (hK : ∀ x : X, {y | ∃ k ∈ K, k x = y}.Finite)
    (F : Set (Perm X)) (hF : F.Countable) :
    Subgroup.closure ((K : Set (Perm X)) ∪ F) ≠ ⊤ := by
  let : Countable F := hF
  -- A single symbol covers all elements of K. Each further symbol covers f and f⁻¹.
  let T : Option F → X → Set X
    | none, x => {y | ∃ k ∈ K, k x = y}
    | some f, x => {f.val x, f.val⁻¹ x}
  have hT : ∀ i x, (T i x).Finite := by
    rintro (_ | f) x
    · exact hK x
    · exact (Set.finite_singleton _).insert _
  have letter : ∀ a ∈ (K : Set (Perm X)) ∪ F,
      ∃ i, ∀ x, a x ∈ T i x ∧ a⁻¹ x ∈ T i x := by
    rintro a (ha | ha)
    · exact ⟨none, fun _ => ⟨⟨a, ha, rfl⟩, ⟨a⁻¹, K.inv_mem ha, rfl⟩⟩⟩
    · exact ⟨some ⟨a, ha⟩, fun _ => ⟨Or.inl rfl, Or.inr rfl⟩⟩
  -- A word of symbols allows finitely many outcomes at each fixed point.
  let W (l : List (Option F)) (x : X) : Set X :=
    l.foldr (fun i s => ⋃ y ∈ s, T i y) {x}
  have hW : ∀ l x, (W l x).Finite := by
    intro l x
    induction l with
    | nil => exact Set.finite_singleton x
    | cons i l ih => exact ih.biUnion (fun y _ => hT i y)
  have hword : ∀ g ∈ Subgroup.closure ((K : Set (Perm X)) ∪ F),
      ∃ l, ∀ x, g x ∈ W l x := by
    intro g hmem
    induction hmem using Subgroup.closure_induction_left with
    | one => exact ⟨[], fun _ => rfl⟩
    | mul_left a ha b _ ih =>
      obtain ⟨i, hi⟩ := letter a ha
      obtain ⟨l, hl⟩ := ih
      exact ⟨i :: l, fun x => Set.mem_iUnion₂.mpr ⟨b x, hl x, (hi (b x)).1⟩⟩
    | inv_mul_cancel a ha b _ ih =>
      obtain ⟨i, hi⟩ := letter a ha
      obtain ⟨l, hl⟩ := ih
      exact ⟨i :: l, fun x => Set.mem_iUnion₂.mpr ⟨b x, hl x, (hi (b x)).2⟩⟩
  obtain ⟨g, hg⟩ := avoid_finite_images W hW
  intro htop
  exact (hword g (htop.symm ▸ Subgroup.mem_top g)).elim hg

end Bergman
