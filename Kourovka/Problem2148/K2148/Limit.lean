import Mathlib.Basic.Countable.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! Ascending kernels and the elimination of free pairs in a quotient. -/

namespace K2148

variable {E : Type} [Group E]

/-- The kernel in the limit consists precisely of the relations imposed at some stage. -/
def unionN (N : ℕ → Subgroup E) (hm : Monotone N) : Subgroup E where
  carrier := {x | ∃ i, x ∈ N i}
  one_mem' := ⟨0, (N 0).one_mem⟩
  mul_mem' := by
    rintro x y ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨max i j, (N (max i j)).mul_mem (hm (le_max_left i j) hi)
      (hm (le_max_right i j) hj)⟩
  inv_mem' := by
    rintro x ⟨i, hi⟩
    exact ⟨i, (N i).inv_mem hi⟩

theorem mem_unionN {N : ℕ → Subgroup E} {hm : Monotone N} {x : E} :
    x ∈ unionN N hm ↔ ∃ i, x ∈ N i := Iff.rfl

instance unionN_normal (N : ℕ → Subgroup E) (hm : Monotone N)
    [hn : ∀ i, (N i).Normal] : (unionN N hm).Normal where
  conj_mem := by
    rintro x ⟨i, hi⟩ y
    exact ⟨i, (hn i).conj_mem x hi y⟩

/-- A pair of elements in a quotient can be lifted by choosing its two preimages. -/
theorem lift_pair {G : Type} [Group G] (p : E →* G) (hp : Function.Surjective p)
    (f : FreeGroup Bool →* G) : ∃ g : FreeGroup Bool →* E, p.comp g = f := by
  let a (i : Bool) := Function.surjInv hp (f (FreeGroup.of i))
  refine ⟨FreeGroup.lift a, ?_⟩
  apply FreeGroup.lift.symm.injective
  funext i
  change p (FreeGroup.lift a (FreeGroup.of i)) = f (FreeGroup.of i)
  rw [FreeGroup.lift_apply_of]
  exact Function.surjInv_eq hp _

/-- A nontrivial relation on each lifted pair prevents an embedding in the quotient. -/
theorem no_free (N : Subgroup E) [N.Normal]
    (h : ∀ f : FreeGroup Bool →* E, ∃ w, w ≠ 1 ∧ f w ∈ N) :
    ∀ f : FreeGroup Bool →* E ⧸ N, ¬ Function.Injective f := by
  intro f hf
  obtain ⟨g, hg⟩ := lift_pair (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) f
  obtain ⟨w, hw, hN⟩ := h g
  apply hw
  apply hf
  rw [map_one, ← hg]
  exact (QuotientGroup.eq_one_iff (g w)).mpr hN

/-- The two generator images parametrize all homomorphisms out of the rank-two free group. -/
theorem enumerate (E : Type) [Group E] [Countable E] :
    ∃ a : ℕ → (FreeGroup Bool →* E), Function.Surjective a := by
  obtain ⟨a, ha⟩ := exists_surjective_nat (Bool → E)
  exact ⟨FreeGroup.lift ∘ a, FreeGroup.lift.surjective.comp ha⟩

end K2148
