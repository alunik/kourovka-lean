import K1618.ShiftVectors
import K1618.ShiftLift

/-! The identity turning the product of conjugates into a commutator. -/

noncomputable section
namespace K1618.Shift
open SemidirectProduct
open scoped commutatorElement

section Iteration

variable {G Y : Type} [Group G] [Group Y]

theorem map_double (f : G →* Y) (s x : G) :
    f (doubleConj s x) = doubleConj (f s) (f x) := by
  simp only [doubleConj, map_mul, map_inv]

/-- Each step after the first is a commutator with T, until its depth is exhausted. -/
theorem witness_mem {m : ℕ} {T h s : G} (hT : T ∈ Subgroup.derivedSeries G m)
    (grow : ∀ r : ℕ, T * (doubleConj s)^[r+1] h * T⁻¹ =
      doubleConj s ((doubleConj s)^[r+1] h) * (doubleConj s)^[r+1] h)
    (j : ℕ) (hj : j ≤ m+1) :
    (doubleConj s)^[j+1] h ∈ Subgroup.derivedSeries G j := by
  induction j with
  | zero =>
    rw [Subgroup.derivedSeries_zero]
    exact Subgroup.mem_top _
  | succ j ih =>
    have hj' : j ≤ m := Nat.le_of_succ_le_succ hj
    have ht := Subgroup.derivedSeries_antitone G hj' hT
    have he : (doubleConj s)^[j+1+1] h = ⁅T,(doubleConj s)^[j+1] h⁆ := by
      rw [commutatorElement_def, grow j, mul_inv_cancel_right, Function.iterate_succ_apply']
    rw [he, Subgroup.derivedSeries_succ]
    exact Subgroup.commutator_mem_commutator ht (ih (hj'.trans (Nat.le_succ _)))

end Iteration

variable {Q A B W G : Type} [Group Q] [AddCommGroup A] [AddCommGroup B]
  [Group W] [LinearOrder W] [Group G] {S : Stage Q A} {E : Step S B}
  {m : ℕ} {D : Signed S} {U : Deep D m}
  (L : ShiftSpec E W) (f : G →* Ambient L.δ) {h t' T : G} [LinearOrder B]

theorem image_iterate (hp : Positive U E)
    (fh : f h = inl (L.v E.v)) (ft : f t' = t L.δ) (r : ℕ) :
    f ((doubleConj (t' * h * t'⁻¹))^[r] h) = inl (L.v (b E r)) := by
  induction r with
  | zero => exact fh
  | succ r ih =>
    rw [Function.iterate_succ_apply', map_double, ih, map_mul, map_mul, map_inv, ft, fh,
      t_conj, ← map_double, double_vector L hp]

theorem iterate_growth (hp : Positive U E) (hf : Function.Injective f)
    (fh : f h = inl (L.v E.v)) (ft : f t' = t L.δ)
    {w : W} (fT : f T = inl w) (hw : L.q w = S.base U.a) (r : ℕ) :
    let s := t' * h * t'⁻¹
    let x := (doubleConj s)^[r+1] h
    T * x * T⁻¹ = doubleConj s x * x := by
  dsimp only
  apply hf
  rw [map_mul, map_mul, map_mul, map_inv, fT, image_iterate L f hp fh ft,
    ← Function.iterate_succ_apply' (doubleConj (t' * h * t'⁻¹)) (r+1) h, image_iterate L f hp fh ft]
  rw [← map_inv, ← map_mul, ← map_mul, growth L hp hw, map_mul]

end K1618.Shift
