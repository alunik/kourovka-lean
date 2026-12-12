import Caprace.Aggregate
import Caprace.RateAbsorb

/-! The same sheet number must work simultaneously for all word radii. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Filter Finset
namespace Caprace
open Cost ExcTree

def HasSpineEstimate (n : ℕ) : Prop :=
  ∀ R, ∃ Gd : Finset (Forest n R), (Fintype.card (Forest n R) : ℝ) / 2 ≤ Gd.card ∧
    SpineBound Gd

theorem bias_of_estimates (h : ∀ n, 401 ≤ n+1 → HasSpineEstimate n) :
    ∃ K : Subgroup (FreeGroup Bool), FreeGroup.of true ∈ K ∧ Commensurated K ∧ LetterBias K := by
  obtain ⟨C,hC,habs⟩ := Rates.eventually_fixed_rate
  obtain ⟨d,⟨hc,hl⟩,hd⟩ := ((habs.and (eventually_weight_ge_one C Cost.A hC.le A_pos)).and
    (eventually_ge_atTop 401)).exists
  cases d with
  | zero => omega
  | succ n =>
    have hall : ∀ R, ∃ D : Schreier.Data n, D.biasUpTo R := by
      intro R
      obtain ⟨Gd,hg,hh⟩ := h n hd R
      exact successful hh (C := C) hc hC.le (by omega) hg (hl rate)
    obtain ⟨D,hb⟩ := Schreier.Data.of_finite_radii hall
    exact ⟨D.K,D.b_mem,commensurated_of_generators _ D.of_mem_commensurator,hb⟩

end Caprace
