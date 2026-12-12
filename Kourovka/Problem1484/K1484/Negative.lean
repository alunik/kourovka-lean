import K1484.ChangesPt
import K1484.Fiber
import K1484.Obstruction
import K1484.Free
import K1484.WordMaps

/-! The fiber of h over the identity cannot be the fiber of a basis member. -/
namespace K1484
open Aff
variable {R : Type} [Ring R] [CharP R 3] {H : Subgroup Rˣ}

private lemma active_fiber (x : Fin 3 → Aff H)
    (ha : valR (x 0).lin * valR (x 1).lin = -(valR (x 1).lin * valR (x 0).lin))
    (h : hw (x 0) (x 1) (x 2) = 1) :
    ∃ s e : R, x = shift s ∘ scale e ∘ seed (x 0).lin (x 1).lin := by
  obtain ⟨s,p,q,hp,hq,hr⟩ := center (x 0) (x 1) ha
  obtain ⟨t, ht⟩ := as_pt s (x 2)
  have heq : pt s (x 2).lin (p + (1-valR (x 0).lin)*t) = 1 := by
    rw [← hw_pt ha hr, hp, hq, ht, h]
  have hw1 : (x 2).lin = 1 := congrArg Aff.lin heq
  have hd : p+(1-valR (x 0).lin)*t = 0 := by
    simpa only [pt_tr,hw1,valR_one,sub_self,zero_mul,zero_add,one_tr]
      using congrArg Aff.tr heq
  have he := Changes.recover ha hr t
  rw [hd, Changes.L, mul_zero, zero_add] at he
  refine ⟨s, q+(1-valR (x 1).lin)*t, ?_⟩
  apply Eq.trans _ (seed_eq (x 0).lin (x 1).lin s p q t _ hd rfl he)
  rw [hw1] at ht
  funext i
  fin_cases i <;> simp [hp,hq,ht]

private def output (D : TorusData H) (u v : R) : Fin 3 → Aff H :=
  ![⟨u,D.X⟩, ⟨v,D.Y⟩, 1]

private lemma preimage_active [IsDomain R] (D : TorusData H)
    (E : F (Aff H) 3 ≃* F (Aff H) 3) (x : Fin 3 → Aff H) (u v : R)
    (hx : basisWords E x = output D u v) (h : hw (x 0) (x 1) (x 2) = 1) :
    valR (x 0).lin * valR (x 1).lin = -(valR (x 1).lin * valR (x 0).lin) := by
  rcases D.dich (x 0).lin (x 1).lin with hc | ha
  · rw [hw_comm hc] at h
    have hc' : Commute (x 0).lin (x 1).lin := valR_injective hc
    have co : Commute (basisWords E x 0).lin (basisWords E x 1).lin :=
      comm_pair_words x (E (gen _ 0)) (E (gen _ 1)) hc' (by rw [h,one_lin])
    rw [hx] at co
    change D.X * D.Y = D.Y * D.X at co
    have hcXY : valR D.X * valR D.Y = valR D.Y * valR D.X :=
      congrArg (valR (H := H)) co
    have hzero := eq_neg_iff_add_eq_zero.mp (hcXY.symm.trans D.anti)
    have hne : valR D.Y * valR D.X ≠ 0 := mul_ne_zero D.Y.val.ne_zero D.X.val.ne_zero
    apply False.elim
    apply hne
    exact (Obstruction.doubleNeg _).symm.trans (by rw [hzero, neg_zero])
  · exact ha

theorem nonprimitive [IsDomain R] (D : TorusData H) : ¬ Primitive (exampleWord (Aff H)) := by
  intro hprim
  obtain ⟨E,hE⟩ := (primitive_iff 2 _).mp hprim
  let pre := fun u v => basisWords E.symm (output D u v)
  have undo (u v : R) : basisWords E (pre u v) = output D u v :=
    basisWords_rightInverse E _
  have same (u v : R) (i : Fin 3) : (pre u v i).lin = (pre 0 0 i).lin := by
    have hz : scale (H := H) 0 ∘ output D u v = output D 0 0 := by
      funext j
      fin_cases j <;> apply Aff.ext <;> simp [output]
    have he := basisWords_map E.symm (scale 0) (output D u v)
    rw [hz] at he
    exact (congrArg Aff.lin (congrFun he i)).symm
  let src := seed (pre 0 0 0).lin (pre 0 0 1).lin
  let y := basisWords E src
  apply Obstruction.cannot_span D (y 0).tr (y 1).tr
  intro u v
  have heq : hw (pre u v 0) (pre u v 1) (pre u v 2) = 1 := by
    have h := congrFun (undo u v) 2
    change (E (gen _ 2)).val (pre u v) = 1 at h
    rw [hE] at h
    exact h
  have ha := preimage_active D E (pre u v) u v (undo u v) heq
  obtain ⟨s,e,hx⟩ := active_fiber _ ha heq
  rw [same u v 0, same u v 1] at hx
  have hy : output D u v = shift s ∘ scale e ∘ y := by
    rw [← undo u v,hx, basisWords_map, basisWords_map]
  have h0 : (y 0).lin = D.X := (congrArg Aff.lin (congrFun hy 0)).symm
  have h1 : (y 1).lin = D.Y := (congrArg Aff.lin (congrFun hy 1)).symm
  refine ⟨s,e,?_,?_⟩
  · rw [← h0]
    exact congrArg Aff.tr (congrFun hy 0)
  · rw [← h1]
    exact congrArg Aff.tr (congrFun hy 1)

end K1484
