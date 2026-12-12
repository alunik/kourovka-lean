import Dual.Basic

noncomputable section
namespace MaxDual

/-- A set belonging to one prescribed ultrafilter and to no other member of a finite family. -/
private theorem isolate (s : Finset (Ultrafilter ℕ)) (U : s) :
    ∃ A : Set ℕ, ∀ V : s, A ∈ V.val ↔ U = V := by
  have separate (V : s) : ∃ B : Set ℕ, B ∈ U.val ∧ (B ∈ V.val → U = V) := by
    by_cases he : U = V
    · exact ⟨Set.univ, Filter.univ_mem, fun _ => he⟩
    have hn : ¬ (V.val : Filter ℕ) ≤ (U.val : Filter ℕ) :=
      fun h => he (Subtype.ext (Ultrafilter.eq_of_le h).symm)
    rw [Filter.le_def] at hn
    push Not at hn
    obtain ⟨B, hU, hV⟩ := hn
    exact ⟨B, hU, fun h => (hV h).elim⟩
  choose B belongs forces using separate
  refine ⟨⋂ V, B V, fun V => ?_⟩
  rw [← Ultrafilter.mem_coe, Filter.iInter_mem]
  constructor
  · exact fun h => forces V (h V)
  · rintro rfl
    exact belongs

/-- For every finite subfamily its separating indicators give dual coordinate forms. -/
theorem independent : LinearIndependent ℤ ev := by
  classical
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  choose A hA using isolate s
  let probe (U : s) : (G →+ ℤ) →ₗ[ℤ] ℤ :=
    (AddMonoidHom.eval (unitOn (A U))).toIntLinearMap
  refine LinearIndependent.of_pairwise_dual_eq_zero_one _ probe ?_ ?_
  · intro U V hne
    change ev V.val (unitOn (A U)) = 0
    rw [ev_unitOn, ite_eq_right (mt (hA U V).mp hne)]
  · intro U
    change ev U.val (unitOn (A U)) = 1
    rw [ev_unitOn, ite_eq_left ((hA U U).mpr rfl)]

theorem full_rank (hs : ⊤ ≤ Submodule.span ℤ (Set.range ev)) :
    Module.Free ℤ (G →+ ℤ) ∧ Module.rank ℤ (G →+ ℤ) = 2 ^ (2 ^ Cardinal.aleph0 : Cardinal) := by
  let b := Module.Basis.mk independent hs
  refine ⟨Module.Free.of_basis b, b.mk_eq_rank''.symm.trans ?_⟩
  rw [Cardinal.mk_ultrafilter_of_infinite, Cardinal.mk_nat]

end MaxDual
