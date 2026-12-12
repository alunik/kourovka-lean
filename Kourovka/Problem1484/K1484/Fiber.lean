import K1484.AffineBase
import K1484.FreeCore

namespace K1484
open Aff
variable {R : Type} [Ring R] {H : Subgroup Rˣ}

lemma lin_word_comm (x : Fin 3 → Aff H) (u : H) (w : F (Aff H) 3)
    (hc : ∀ i, Commute u (x i).lin) : Commute u (w.val x).lin := by
  induction w using word_induction with
  | generator i => exact hc i
  | one => exact Commute.one_right u
  | mul a b ha hb => exact ha.mul_right hb
  | inv a ha => exact ha.inv_right

lemma comm_pair_words (x : Fin 3 → Aff H) (a b : F (Aff H) 3)
    (hc : Commute (x 0).lin (x 1).lin) (hw : (x 2).lin = 1) :
    Commute (a.val x).lin (b.val x).lin := by
  apply lin_word_comm
  intro i
  apply Commute.symm
  apply lin_word_comm
  intro j
  have cases3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases cases3 i with rfl | rfl | rfl <;>
    rcases cases3 j with rfl | rfl | rfl <;>
    first | exact hc | exact hc.symm | exact Commute.refl _ |
      (rw [hw]; first | exact Commute.one_right _ | exact Commute.one_left _)

def seed (A B : H) : Fin 3 → Aff H :=
  ![⟨(1-valR A)*(1+valR A), A⟩,
    ⟨1+(1-valR B)*(1+valR A), B⟩, ⟨-(1+valR A),1⟩]

lemma seed_eq (A B : H) (s p q t e : R)
    (hp : p + (1-valR A)*t = 0) (hq : q + (1-valR B)*t = e)
    (ht : -((1+valR A)*e) = t) :
    ![pt s A p, pt s B q, pt s 1 t] = shift s ∘ scale e ∘ seed A B := by
  have hp' : p = -((1-valR A)*t) := eq_neg_of_add_eq_zero_left hp
  have hq' : q = e - (1-valR B)*t := eq_sub_of_add_eq hq
  subst p q t
  funext i
  fin_cases i <;> apply Aff.ext <;>
    simp [seed] <;> noncomm_ring

end K1484
