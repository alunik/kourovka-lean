import K1484.ChangesPt

/-! The substitution of §3 hits a scaled copy of every tuple. The changes of §4 are inverse. -/
namespace K1484
open Aff
variable {R : Type} [Ring R] [CharP R 3] {H : Subgroup Rˣ}

namespace Changes

theorem triple_repr (x : Fin 3 → Aff H)
    (ha : valR (x 0).lin * valR (x 1).lin = -(valR (x 1).lin * valR (x 0).lin)) :
    ∃ s p q t : R, (1 + valR (x 1).lin) * p + (1 + valR (x 0).lin) * q = 0 ∧
      x = triple s (x 0).lin (x 1).lin (x 2).lin p q t := by
  obtain ⟨s, p, q, hp, hq, hr⟩ := center (x 0) (x 1) ha
  obtain ⟨t, ht⟩ := as_pt s (x 2)
  refine ⟨s, p, q, t, hr, ?_⟩
  funext i
  fin_cases i <;> simp [triple, hp, hq, ht]

theorem quad_repr (x : Fin 4 → Aff H)
    (ha : valR (x 0).lin * valR (x 1).lin = -(valR (x 1).lin * valR (x 0).lin)) :
    ∃ s p q t j : R, (1 + valR (x 1).lin) * p + (1 + valR (x 0).lin) * q = 0 ∧
      x = quad s (x 0).lin (x 1).lin (x 2).lin (x 3).lin p q t j := by
  obtain ⟨s, p, q, hp, hq, hr⟩ := center (x 0) (x 1) ha
  obtain ⟨t, ht⟩ := as_pt s (x 2)
  obtain ⟨j, hj⟩ := as_pt s (x 3)
  refine ⟨s, p, q, t, j, hr, ?_⟩
  funext i
  fin_cases i <;> simp [quad, hp, hq, ht, hj]

omit [CharP R 3] in
theorem L_mul_right (A B : H) (d e b : R) :
    L A B (d * b) (e * b) = L A B d e * b := by
  simp only [L, neg_mul, add_mul, mul_assoc]

omit [CharP R 3] in
/-- For the scaled lift, choose the second centered translation after prescribing the first. -/
theorem lift_rel (D : TorusData H) (A B : H) (e : R) :
    (1 + valR B) * (e * (1 - valR A ^ 2)) +
      (1 + valR A) * (-((1 - valR A) * (1 + valR B) * e)) = 0 := by
  calc
    _ = ((1 + valR B) * e) * (1 - valR A ^ 2) -
      (1 - valR A ^ 2) * ((1 + valR B) * e) := by noncomm_ring
    _ = 0 := by rw [sub_mul, one_mul, mul_sub, mul_one, D.central, sub_self]

variable {A B : H} {p q : R} (ha : valR A * valR B = -(valR B * valR A))
  (hr : (1 + valR B) * p + (1 + valR A) * q = 0)

include ha hr

theorem alpha_hw_pt (s : R) (W : H) (t : R) :
    let y := alpha (triple s A B W p q t)
    hw (y 0) (y 1) (y 2) = pt s W t := by
  dsimp only
  rw [alpha_pt ha hr]
  change hw (pt s A (t - (1 - valR A) * L A B t p))
    (pt s B (p - (1 - valR B) * L A B t p)) (pt s W (L A B t p)) = pt s W t
  rw [hw_pt ha (decoded_rel ha t p), sub_add_cancel]

theorem alpha_scale_pt [IsDomain R] (D : TorusData H) (s : R) (W : H) (t : R) :
    ∃ (b : R) (y : Fin 3 → Aff H), b ≠ 0 ∧
      alpha y = scale b ∘ triple s A B W p q t := by
  let b := 1 - valR A ^ 2
  let d := p + (1 - valR A) * t
  let e := q + (1 - valR B) * t
  refine ⟨b, triple (s * b) A B W (e * b) (-((1 - valR A) * (1 + valR B) * e)) (d * b),
    scale_ne_zero ha, ?_⟩
  have hd : d * b - (1 - valR A) * (t * b) = p * b := by
    unfold d
    rw [add_mul, mul_assoc, add_sub_cancel_right]
  have he : e * b - (1 - valR B) * (t * b) = q * b := by
    unfold e
    rw [add_mul, mul_assoc, add_sub_cancel_right]
  rw [alpha_pt ha (lift_rel D A B e), L_mul_right, show L A B d e = t from recover ha hr t,
    hd, he]
  funext i
  fin_cases i <;> simp [triple]

theorem beta_gamma_pt (s : R) (W Z : H) (t j : R) :
    beta (gamma (quad s A B W Z p q t j)) = quad s A B W Z p q t j := by
  rw [gamma_pt ha hr]
  dsimp only
  rw [beta_pt ha (decoded_rel ha _ _)]
  simp only [sub_add_cancel, recover ha hr, add_sub_cancel_right]

theorem gamma_beta_pt (s : R) (W Z : H) (t j : R) :
    gamma (beta (quad s A B W Z p q t j)) = quad s A B W Z p q t j := by
  rw [beta_pt ha hr]
  dsimp only
  rw [gamma_pt ha (decoded_rel ha _ _)]
  simp only [sub_add_cancel, recover ha hr, add_sub_cancel_right]

end Changes

open Changes

theorem alpha_hw (D : TorusData H) (x : Fin 3 → Aff H) :
    hw (alpha x 0) (alpha x 1) (alpha x 2) = x 2 := by
  rcases D.dich (x 0).lin (x 1).lin with hc | ha
  · rw [alpha_comm x hc, hw_comm hc]
  obtain ⟨s, p, q, t, hr, hx⟩ := triple_repr x ha
  rw [hx]
  exact alpha_hw_pt ha hr s (x 2).lin t

theorem alpha_scale [IsDomain R] (D : TorusData H) (x : Fin 3 → Aff H) :
    ∃ (e : R) (y : Fin 3 → Aff H), e ≠ 0 ∧ alpha y = scale e ∘ x := by
  rcases D.dich (x 0).lin (x 1).lin with hc | ha
  · refine ⟨1, x, one_ne_zero, ?_⟩
    rw [alpha_comm x hc]
    funext i
    apply Aff.ext <;> simp
  obtain ⟨s, p, q, t, hr, hx⟩ := triple_repr x ha
  rw [hx]
  exact alpha_scale_pt ha hr D s (x 2).lin t

theorem beta_gamma (D : TorusData H) (x : Fin 4 → Aff H) : beta (gamma x) = x := by
  rcases D.dich (x 0).lin (x 1).lin with hc | ha
  · rw [gamma_comm x hc, beta_comm x hc]
  obtain ⟨s, p, q, t, j, hr, hx⟩ := quad_repr x ha
  rw [hx]
  exact beta_gamma_pt ha hr s (x 2).lin (x 3).lin t j

theorem gamma_beta (D : TorusData H) (x : Fin 4 → Aff H) : gamma (beta x) = x := by
  rcases D.dich (x 0).lin (x 1).lin with hc | ha
  · rw [beta_comm x hc, gamma_comm x hc]
  obtain ⟨s, p, q, t, j, hr, hx⟩ := quad_repr x ha
  rw [hx]
  exact gamma_beta_pt ha hr s (x 2).lin (x 3).lin t j

end K1484
