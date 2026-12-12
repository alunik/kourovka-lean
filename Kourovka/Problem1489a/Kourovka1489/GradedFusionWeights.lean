import Kourovka1489.GradedFusion
import Kourovka1489.WeightsRank

/-! Homogeneity and finite generation of the reduced lower central grades. -/

namespace Kourovka1489.Graded

theorem homogeneous (G : Type*) [Group G] (p : ℕ) [Fact p.Prime] :
    Weights.Homogeneous (W G p) := by
  intro m n x y hx hy
  cases m with
  | zero =>
    have h : x = 0 := (Submodule.mem_bot (ZMod p)).mp hx
    rw [h, zero_lie]
    exact (W G p _).zero_mem
  | succ i =>
    cases n with
    | zero =>
      have h : y = 0 := (Submodule.mem_bot (ZMod p)).mp hy
      rw [h, lie_zero]
      exact (W G p _).zero_mem
    | succ j =>
      rw [show i.succ + j.succ = i+j+1+1 by omega]
      exact lie_W (i := i) (j := j) hx hy

theorem finite_grades {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) : ∀ n, Module.Finite (ZMod p) (W G p n) := by
  let : Group.IsNilpotent G := hG.isNilpotent
  intro n
  infer_instance

end Kourovka1489.Graded
