import K131.ModeOrbit
import K131.ModeNumber

open Equiv
open scoped Classical
noncomputable section
namespace K131
namespace Mode
variable {T X : Type}

def rep (H : PG X) (t : Label H) : X := t.property.choose

theorem lab_rep (H : PG X) (t : Label H) : lab H (rep H t) = t :=
  Subtype.ext t.property.choose_spec

private def sigmaPart (c : T → ℕ) (t : T) :
    Fin (c t) ≃ Fiber (fun p : Σ u, Fin (c u) => p.1) t where
  toFun i := ⟨⟨t, i⟩, rfl⟩
  invFun p := cast (congrArg (fun u => Fin (c u)) p.property) p.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨u,j⟩,h⟩
    change u = t at h
    subst t
    rfl

theorem realize [Fintype T] (c : T → ℕ) :
    ∃ (m : ℕ) (u : Fin m → T), count u = c := by
  let P := Σ t, Fin (c t)
  let e := Fintype.equivFin P
  refine ⟨Fintype.card P, fun i => (e.symm i).1, ?_⟩
  funext t
  let a := Equiv.subtypeEquivOfSubtype (p := fun p : P => p.1 = t) e.symm
  exact (Nat.card_congr (a.trans (sigmaPart c t).symm)).trans (Nat.card_fin _)

theorem wt_lab (H : PG X) (z : X) : count (lab H) (lab H z) = wt H z := by
  apply Nat.card_congr
  exact Equiv.subtypeEquiv (Equiv.refl X) (lab_eq_iff H z)

theorem wt_positive [Fintype X] (H : PG X) (z : X) : 0 < wt H z :=
  Nat.card_pos_iff.mpr ⟨⟨⟨z, 1, H.one_mem, rfl⟩⟩, inferInstance⟩

theorem degree_bounds [Fintype T] (c x : T → ℕ) (w : ℕ) (hw : 0 < w)
    (hc : ∀ t, c t = x t / w) :
    (∑ t, c t) * w ≤ ∑ t, x t ∧
    (∑ t, x t) ≤ ((∑ t, c t) + Fintype.card T) * w := by
  constructor
  · rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro t _
    rw [hc]
    exact Nat.div_mul_le_self _ _
  · have h : (∑ t, x t) ≤ ∑ t, (c t * w + w) := by
      apply Finset.sum_le_sum
      intro t _
      rw [hc]
      exact (Nat.lt_div_mul_add hw).le
    simpa only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, add_mul] using h

end Mode
open Mode

theorem rk_W_outer {X : Type} [Fintype X] (H : PG X) (m : ℕ) :
    rk (W H (Fin m)) ≤ (m+1) ^ rk H := by
  let G := W H (Fin m)
  let a (t : Label G) := labs H (rep G t)
  have h (t : Label G) (u : Label H) : count (a t) u < m + 1 := by
    have hle := Fintype.card_subtype_le (fun i => a t i = u)
    apply Nat.lt_succ_of_le
    simpa only [count, Fiber, Nat.card_eq_fintype_card, Fintype.card_fin] using hle
  let code : Label G → Label H → Fin (m+1) := fun t u => ⟨_,h t u⟩
  have hi : Function.Injective code := by
    intro t s he
    have hc : count (a s) = count (a t) :=
      funext fun u => congrArg Fin.val (congrFun he.symm u)
    have hl := (lab_eq_iff G (rep G s) (rep G t)).mpr (mem_of_counts H _ _ hc)
    simpa only [lab_rep] using hl
  have hle := Nat.card_le_card_of_injective code hi
  rw [Nat.card_fun, Nat.card_fin] at hle
  exact hle

/-- Choose the number of coordinates from the component orbit sizes.
There is a maximum orbit with exactly one occurrence of the specified color. -/
theorem mode {X : Type} [Fintype X] (H : PG X) (z : X) :
    ∃ (m : ℕ) (y : Fin m → X) (i : Fin m), Largest (W H (Fin m)) y ∧ y i = z ∧
      (∀ j, y j ∈ Orb H z → j = i) ∧ m * wt H z ≤ Fintype.card X ∧
      Fintype.card X ≤ (m + rk H) * wt H z := by
  have hw := wt_positive H z
  obtain ⟨m,u,hu⟩ := realize (fun t => count (lab H) t / wt H z)
  let pick (t : Label H) := if t = lab H z then z else rep H t
  have hp (t : Label H) : lab H (pick t) = t := by
    unfold pick
    split
    · exact ‹t = lab H z›.symm
    · exact lab_rep H t
  let y : Fin m → X := fun i => pick (u i)
  have hy : labs H y = u := funext fun i => hp (u i)
  have hc (t : Label H) : count (labs H y) t = count (lab H) t / wt H z := by
    rw [hy,hu]
  have one : Nat.card (Fiber u (lab H z)) = 1 := by
    have hz := congrFun hu (lab H z)
    change count u (lab H z) = count (lab H) (lab H z) / wt H z at hz
    rw [wt_lab, Nat.div_self hw] at hz
    exact hz
  obtain ⟨hs,⟨i⟩⟩ := Nat.card_eq_one_iff_unique.mp one
  refine ⟨m,y,i.val,?_,?_,?_,?_⟩
  · intro v
    exact compare_cards (count (lab H)) (count (labs H y)) (count (labs H v))
      (wt H z) hw hc (by rw [sum_counts, sum_counts]) (wt_formula H y) (wt_formula H v)
  · have hi' : u i.val = lab H z := i.property
    simp [y, pick, hi']
  · intro j hj
    have hj' : u j = lab H z := by
      rw [← hy]
      exact (lab_eq_iff H z (y j)).mpr hj
    exact congrArg Subtype.val (hs.elim ⟨j,hj'⟩ i)
  · have hb := degree_bounds _ _ _ hw hc
    rw [sum_counts, sum_counts, Fintype.card_fin] at hb
    simpa only [rk, Nat.card_eq_fintype_card, Label] using hb

end K131
