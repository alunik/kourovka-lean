import K419.Support
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! Size and residual finiteness of the example, and the obstruction from A₅. -/

namespace K419

private theorem support_countable (Q : Type*) [Group Q] [Finite Q] :
    Countable ↥(supportGroup Q) := by
  -- The additive tag makes the identity the distinguished zero of a finitely
  -- supported function. We only need an injection of sets here.
  have : Countable (Additive Q) := Countable.of_equiv Q Additive.ofMul
  let encode : ↥(supportGroup Q) → (Rows Q × ℕ →₀ Additive Q) :=
    fun r => Finsupp.ofSupportFinite (fun i => Additive.ofMul (r.val i)) r.property.2
  refine Function.Injective.countable (f := encode) ?_
  intro r s h
  apply Subtype.ext
  funext i
  exact Additive.ofMul.injective (congrArg (fun f : Rows Q × ℕ →₀ Additive Q => f i) h)

private theorem support_infinite (Q : Type*) [Group Q] [Nontrivial Q] :
    Infinite ↥(supportGroup Q) := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (1 : Q)
  let row : Rows Q := ⟨Subgroup.zpowers x, by intro H _; infer_instance⟩
  let spike (n : ℕ) (i : Rows Q × ℕ) : Q := if i = (row, n) then x else 1
  have hmem (n : ℕ) : spike n ∈ supportGroup Q := by
    refine ⟨fun i => ?_, (Set.finite_singleton (row, n)).subset ?_⟩
    · by_cases hi : i = (row, n)
      · subst i
        rw [show spike n (row, n) = x by simp [spike]]
        exact Subgroup.mem_zpowers x
      · rw [show spike n i = 1 by simp [spike, hi]]
        exact i.1.val.one_mem
    · intro i hi
      by_contra h
      exact hi (ite_eq_right (show i ≠ (row, n) from h))
  let e : ℕ → ↥(supportGroup Q) := fun n => ⟨spike n, hmem n⟩
  refine Infinite.of_injective e ?_
  intro m n h
  by_contra hmn
  have he := congrArg (fun r : ↥(supportGroup Q) => r.val (row, m)) h
  change spike m (row, m) = spike n (row, m) at he
  simp [spike, hmn, hx] at he

/-- For finite nontrivial Q, adjoining the restricted product yields a
countably infinite residually finite group. -/
theorem witness_size (Q : Type*) [Group Q] [Finite Q] [Nontrivial Q] :
    Countable (Q × ↥(supportGroup Q)) ∧ Infinite (Q × ↥(supportGroup Q)) ∧
      Group.ResiduallyFinite (Q × ↥(supportGroup Q)) := by
  have := support_countable Q
  have := support_infinite Q
  have : Group.ResiduallyFinite (Rows Q × ℕ → Q) := by
    apply Group.residuallyFinite_iff_forall_finiteIndex.mpr
    intro g hg
    funext i
    let ev := Pi.evalMonoidHom (fun _ : Rows Q × ℕ => Q) i
    have := Subgroup.finiteIndex_ker ev
    exact hg ev.ker
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Simplicity would force a soluble A₅ to be abelian, whereas the cycles
(0 1 2) and (0 1 3) do not commute. -/
theorem a5_bad : ¬ LS (alternatingGroup (Fin 5)) := by
  intro h
  have : Group.IsSolvable (⊤ : Subgroup (alternatingGroup (Fin 5))) :=
    h ⊤ (Group.fg_def.mp inferInstance)
  have hs : Group.IsSolvable (alternatingGroup (Fin 5)) :=
    Group.isSolvable_of_surjective
      (MonoidHom.range_eq_top.mp (Subgroup.range_subtype ⊤))
  have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  let a : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by simp⟩
  let b : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 3, by simp⟩
  have he := congrArg (fun g : alternatingGroup (Fin 5) => g.val 0)
    (IsSimpleGroup.comm_iff_isSolvable.mpr hs a b)
  exact (by decide : (2 : Fin 5) ≠ 3) he

end K419
