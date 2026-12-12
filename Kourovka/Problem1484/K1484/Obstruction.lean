import K1484.Data

namespace K1484
namespace Obstruction
variable {R : Type} [Ring R] [CharP R 3] {H : Subgroup Rˣ}

lemma doubleNeg (a : R) : -(a+a) = a := by
  have h := congrArg (fun t : R => t * a) (show (3:R) = 0 by exact CharP.cast_eq_zero R 3)
  change (3:R) * a = 0 * a at h
  rw [zero_mul] at h
  apply neg_eq_iff_add_eq_zero.mpr
  linear_combination (norm := noncomm_ring) h

lemma split (X Y : R) (ha : X*Y = -(Y*X)) :
    (1+Y)*(1-X) + (1+X)*(1-Y) = (-1:R) := by
  calc
    _ = (1+1:R) - (X*Y+Y*X) := by noncomm_ring
    _ = -1 := by rw [ha, neg_add_cancel, sub_zero, ← neg_neg (1+1:R), doubleNeg]

lemma cannot_span (D : TorusData H) (m n : R)
    (hs : ∀ u v : R, ∃ s e : R, u = (1-valR D.X)*s + m*e ∧ v = (1-valR D.Y)*s + n*e) :
    False := by
  let X := valR D.X
  let Y := valR D.Y
  have xy : X * Y = -(Y * X) := D.anti
  let l := (1+Y)*m+(1+X)*n
  let f := m+(1-X)*l
  let g := n+(1-Y)*l
  have hf : (1+Y)*f+(1+X)*g = 0 := by
    calc
      _ = l + ((1+Y)*(1-X)+(1+X)*(1-Y))*l := by unfold f g l; noncomm_ring
      _ = 0 := by rw [split X Y xy]; simp
  have divides : ∀ u v : R, (1+Y)*u+(1+X)*v = 0 → ∃ c, f*c = u := by
    intro u v huv
    obtain ⟨s,e,hu,hv⟩ := hs u v
    have hs' : s = l*e := by
      have he : -s + l*e = 0 := by
        calc
          _ = ((1+Y)*(1-X)+(1+X)*(1-Y))*s+l*e := by rw [split X Y xy]; simp
          _ = (1+Y)*u+(1+X)*v := by rw [hu,hv]; unfold l; noncomm_ring
          _ = 0 := huv
      exact neg_add_eq_zero.mp he
    exact ⟨e, by rw [hu,hs']; unfold f; noncomm_ring⟩
  obtain ⟨c,hc⟩ := divides (1-X^2) (-((1-X)*(1+Y))) (by
    have cxy : X^2 * Y = Y * X^2 := D.central D.X Y
    linear_combination (norm := noncomm_ring) cxy)
  obtain ⟨b,hb⟩ := divides ((1-Y)*(1+X)) (-(1-Y^2)) (by
    have cyx : Y^2 * X = X * Y^2 := D.central D.Y X
    linear_combination (norm := noncomm_ring) -cyx)
  have hX : X * valR (D.X⁻¹) = 1 := D.X.val.mul_inv
  have hY : Y * valR (D.Y⁻¹) = 1 := D.Y.val.mul_inv
  obtain ⟨d,hd⟩ : ∃ d, f*d = (1+Y)*(1+X) := by
    have step : X * (f*b) = ((1+Y)*(1+X))*X := by
      rw [hb]
      calc
        _ = (X-X*Y)*(1+X) := by noncomm_ring
        _ = _ := by rw [xy]; noncomm_ring
    rw [← mul_assoc] at step
    rcases D.homogeneous f c hc with h | h
    · refine ⟨X*b*valR (D.X⁻¹), ?_⟩
      rw [← mul_assoc, ← mul_assoc, ← h, step, mul_assoc, hX, mul_one]
    · refine ⟨-(X*b*valR (D.X⁻¹)), ?_⟩
      rw [mul_neg, ← mul_assoc, ← mul_assoc, ← neg_mul, ← neg_mul, ← h,
          step, mul_assoc, hX, mul_one]
  have hplus : f * (-(d+b)) = 1+X := by
    rw [mul_neg,mul_add,hd,hb, show (1+Y)*(1+X)+(1-Y)*(1+X) = (1+X)+(1+X) by noncomm_ring,
      doubleNeg]
  have hminus : f * (-(d-b)*valR (D.Y⁻¹)) = 1-X := by
    rw [← mul_assoc, mul_neg,mul_sub,hd,hb,
      show (1+Y)*(1+X)-(1-Y)*(1+X) = (1-X)*Y+(1-X)*Y by
        calc
          _ = (Y+Y*X)+(Y+Y*X) := by noncomm_ring
          _ = _ := by rw [sub_mul, xy]; noncomm_ring,
      doubleNeg, mul_assoc,hY,mul_one]
  let z := -(-(d+b) + (-(d-b)*valR (D.Y⁻¹)))
  have hz : f*z = 1 := by
    unfold z
    rw [mul_neg, mul_add, hplus, hminus, show (1+X)+(1-X)=1+1 by noncomm_ring,doubleNeg]
  apply D.nodiv (-(g*z))
  change (1+X) * -(g*z) = 1+Y
  have hg : (1+X)*g = -((1+Y)*f) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hf)
  rw [mul_neg, ← mul_assoc, hg, neg_mul,neg_neg,mul_assoc,hz,mul_one]
end Obstruction
end K1484
