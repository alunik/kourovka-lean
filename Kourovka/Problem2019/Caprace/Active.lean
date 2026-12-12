import Caprace.Actions
import Caprace.Forest
import Caprace.Expansion

/-! Measurability of tree success, stopping, and side costs at a finite level. -/
set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace Caprace.ExcTree
open Cost Stopping

variable {n R j : ℕ} {D E : Forest n R} {t : ExcTree}

def active (D : Forest n R) : Finset ExcTree :=
  (pool R).filter (fun t => Retained (n+1) t ∧ D.data.Success t)

theorem active_admitted (D : Forest n R) : Admitted (n+1) R (active D) := by
  intro t ht
  obtain ⟨hp,hr,hs⟩ := mem_filter.mp ht
  refine ⟨hp,hr,?_⟩
  rintro s xs rfl u hu h
  cases u with
  | bstep => exact (h rfl).elim
  | node v us => exact mem_filter.mpr ⟨child_mem_pool hp hu,
      Schreier.Data.retained_child hr hu, hs.child hu⟩

theorem active_of_history (he : D.history j = E.history j) (ht : t.height ≤ j) :
    t ∈ active D ↔ t ∈ active E := by
  have ha : D.data.Agrees E.data j := fun s _ y => Forest.perm_of_history_eq he s y
  simp only [active, mem_filter]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h => h.agree ha ht, fun h => h.agree ha.symm ht⟩)

theorem level_of_history (he : D.history j = E.history j) (w : ExcTree → ℝ)
    {k : ℕ} (hk : k ≤ j+1) :
    levelSum (active D) height w k = levelSum (active E) height w k := by
  suffices hh : below (active D) height k = below (active E) height k by
    rw [levelSum, levelSum, hh]
  ext t
  simp only [below, mem_filter]
  by_cases h : t.height < k
  · rw [active_of_history he (show t.height ≤ j by omega)]
  · simp only [h, and_false]

theorem available_of_history (he : D.history j = E.history j) (l : List ExcTree) :
    available (active D) j l ↔ available (active E) j l := by
  by_cases h : maxHeight l < j
  · simp only [available,h,true_and]
    exact forall_congr' fun t => forall_congr' fun ht => forall_congr' fun _ =>
      active_of_history he ((height_le_maxHeight ht).trans h.le)
  · simp [available,h]

theorem localWt_history (D : Forest n R) (w : ExcTree → ℝ) (j : ℕ) (p : Decor) :
    localWt (active (D.history j)) w j p = localWt (active D) w j p := by
  have he := D.history_history (le_refl j)
  have ha : allowed (active (D.history j)) w j p ↔ allowed (active D) w j p := by
    simp only [allowed, level_of_history he w (le_refl (j+1)),
      available_of_history he]
  by_cases h : allowed (active D) w j p <;> simp [localWt, ha, h]

theorem bases_of_history (he : D.history t.height = E.history t.height) (w : ExcTree → ℝ) :
    t ∈ bases (active D) w ↔ t ∈ bases (active E) w := by
  simp only [bases, counted, mem_filter, active_of_history he (le_refl t.height),
    level_of_history he w (Nat.le_succ t.height)]

theorem noBad_of_mass {C : ℝ} (D : Forest n R)
    (hl : ∀ t, Retained (n+1) t → t.bCount ≤ t.aCount → 1 ≤ wt C (n+1) t)
    (hm : ∀ t ∈ active D, wt C (n+1) t ≤ ε) : D.data.NoBad R := by
  intro s cs hs hr hc
  by_contra! h
  exact ε_lt.not_ge ((hl _ hr h).trans (hm _ (mem_filter.mpr
    ⟨mem_pool_iff.mpr ⟨⟨s,cs,rfl⟩,hc⟩,hr,hs⟩)))

end Caprace.ExcTree
