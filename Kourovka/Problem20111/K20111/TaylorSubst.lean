import K20111.Induction
import K20111.TaylorBracket

/-! First-order Taylor expansion for formal substitutions with high-order displacement. -/

noncomputable section
open MvPowerSeries
namespace K20111

variable {d e : ℕ} {f : R} {u : V}

/-- The linearization error gains at least one order over the first variation.
For multiplication by a coordinate, the additional error is the product of
the two first differences. -/
theorem subst_taylor (hf : O d f) (hu : Deep 1 u) (h : Deep e (u-X)) (he : 2 ≤ e) :
    O (d+e) (subst u f - f - directional (u-X) f) := by
  have diff {j : ℕ} {a : R} (ha : O j a) : O (j+e-1) (subst u a - a) := by
    simpa only [subst_self, id_eq] using
      ha.subst_diff hu (show Deep 1 X from O.X) h (by omega)
  refine hf.induction (P := fun j a => O (min d j + e)
    (subst u a - a - directional (u-X) a)) (d+1) ?_ ?_ ?_ ?_ ?_ |>.mono (by omega)
  · intro j a b ha hb
    rw [subst_add hu.hs, add_sub_add_comm,
      show directional (u-X) (a+b) = directional (u-X) a + directional (u-X) b by
        simp only [directional, map_add]; ring, add_sub_add_comm]
    exact ha.add hb
  · intro c
    simp only [subst_C, sub_self, directional, pderiv_C, mul_zero, add_zero]
    exact O.zero _
  · intro j a ho ha i
    rw [subst_mul hu.hs, subst_X hu.hs, directional_mul, directional_X,
      show subst u a * u i - a * X i -
          (a * (u-X : V) i + X i * directional (u-X) a) =
        (subst u a - a - directional (u-X) a) * X i + (subst u a - a) * (u-X : V) i by
          rw [Pi.sub_apply]; ring]
    exact ((ha.mul (O.X i)).mono (by omega)).add (((diff ho).mul (h i)).mono (by omega))
  · intro j a _ ha
    exact ha.mono (by omega)
  · intro j a _ ha
    exact ((diff ha).mono (by omega)).sub ((h.directional ha).mono (by omega))

/-- Both the displacement and the input can be replaced by any representatives
of their respective symbols in the first variation. -/
theorem subst_taylor_symbol {v : V} {w : R} (hu : Deep 1 u) (h : Deep e (u-X))
    (hv : Deep (e+1) (u-X-v)) (hw : O d w) (hf : O (d+1) (f-w))
    (hd : 2 ≤ d) (he : 2 ≤ e) :
    O (d+e) (subst u f - f - directional v w) := by
  have diff : O (d+e) (subst u (f-w) - (f-w)) := by
    have h' := hf.subst_diff hu (show Deep 1 X from O.X) h (by omega)
    rw [subst_self, id_eq] at h'
    exact h'.mono (by omega)
  have t := subst_taylor hw hu h he
  have q : O (d+e) (directional (u-X-v) w) := (hv.directional hw).mono (by omega)
  rw [subst_sub hu.hs] at diff
  rw [sub_directional] at q
  convert (diff.add t).add q using 1
  ring

end K20111
