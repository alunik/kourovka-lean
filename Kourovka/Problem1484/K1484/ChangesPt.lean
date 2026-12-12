import K1484.Affine
import K1484.ChangesRing

/-! Evaluations of the four words at a common center, and in the commuting case. -/
namespace K1484

open Aff
variable {R : Type} [Ring R] [CharP R 3] {H : Subgroup Rˣ}

theorem hw_comm {a b : Aff H} (hc : valR a.lin * valR b.lin = valR b.lin * valR a.lin)
    (w : Aff H) : hw a b w = w := by
  simp [hw, sel_comm hc, mT, moveBy, commutatorElement_def]

theorem hw_pt {A B : H} {p q : R} (ha : valR A * valR B = -(valR B * valR A))
    (hr : (1 + valR B) * p + (1 + valR A) * q = 0) (s : R) (W : H) (t : R) :
    hw (pt s A p) (pt s B q) (pt s W t) = pt s W (p + (1 - valR A) * t) := by
  rw [hw, sel_pt ha hr, sel_pt ha hr, mT_trans, pt_lin, trans_mul, moveBy_pt]

namespace Changes

theorem alpha_comm (x : Fin 3 → Aff H)
    (hc : valR (x 0).lin * valR (x 1).lin = valR (x 1).lin * valR (x 0).lin) :
    alpha x = x := by
  funext i
  fin_cases i <;> simp [alpha, sel_comm hc, mT, mL, moveBy, commutatorElement_def]

theorem beta_comm (x : Fin 4 → Aff H)
    (hc : valR (x 0).lin * valR (x 1).lin = valR (x 1).lin * valR (x 0).lin) :
    beta x = x := by
  funext i
  fin_cases i <;> simp [beta, hw_comm hc, sel_comm hc, mT, mL, moveBy, commutatorElement_def]

theorem gamma_comm (x : Fin 4 → Aff H)
    (hc : valR (x 0).lin * valR (x 1).lin = valR (x 1).lin * valR (x 0).lin) :
    gamma x = x := by
  funext i
  fin_cases i <;> simp [gamma, sel_comm hc, mT, mL, moveBy, commutatorElement_def]

def triple (s : R) (A B W : H) (p q t : R) : Fin 3 → Aff H :=
  ![pt s A p, pt s B q, pt s W t]

def quad (s : R) (A B W Z : H) (p q t j : R) : Fin 4 → Aff H :=
  ![pt s A p, pt s B q, pt s W t, pt s Z j]

variable {A B : H} {p q : R} (ha : valR A * valR B = -(valR B * valR A))
  (hr : (1 + valR B) * p + (1 + valR A) * q = 0)

include ha hr

theorem alpha_pt (s : R) (W : H) (t : R) :
    alpha (triple s A B W p q t) =
      triple s A B W (t - (1 - valR A) * L A B t p)
        (p - (1 - valR B) * L A B t p) (L A B t p) := by
  simp [alpha, triple, sel_pt ha hr, L, sub_eq_add_neg]

theorem beta_pt (s : R) (W Z : H) (t j : R) :
    beta (quad s A B W Z p q t j) =
      let e := q + (1 - valR B) * t
      let l := L A B j e
      quad s A B W Z (j - (1 - valR A) * l) (e - (1 - valR B) * l)
        (p + (1 - valR A) * t) l := by
  simp [beta, quad, sel_pt ha hr, hw_pt ha hr, L, sub_eq_add_neg]

theorem gamma_pt (s : R) (W Z : H) (t j : R) :
    gamma (quad s A B W Z p q t j) =
      let e := q + (1 - valR B) * j
      let l := L A B t e
      quad s A B W Z (t - (1 - valR A) * l) (e - (1 - valR B) * l)
        l (p + (1 - valR A) * j) := by
  simp [gamma, quad, sel_pt ha hr, L, sub_eq_add_neg]

end Changes
end K1484
