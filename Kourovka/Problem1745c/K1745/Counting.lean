import K1745.Base

/-! The parameters of a monomial element consist of a rotation and six weights.
The all-ones vector recovers the weights. The zeroth output coordinate then
determines the rotation. -/

namespace K1745

open scoped Fin.CommRing

private abbrev CountingWeight := {x : F // x ^ 11 = 1}

private abbrev CountingData := Fin 6 → CountingWeight

private theorem counting_nonzero (w : CountingWeight) : (w : F) ≠ 0 := by
  intro hz
  have h := w.property
  rw [hz, zero_pow (by decide : 11 ≠ 0)] at h
  exact (by decide : (0 : F) ≠ 1) h

private theorem counting_inverse (w : CountingWeight) : (w : F) ^ 10 * w = 1 := by
  rw [← pow_succ]
  exact w.property

private theorem counting_rot_cancel : ∀ (k : Fin 5) (i : Fin 6), rot (-k) (rot k i) = i := by
  decide +kernel

private def countingMap (k : Fin 5) (d : CountingData) : G where
  toFun v i := (d i : F) * v (rot k i)
  invFun v i := (d (rot (-k) i) : F) ^ 10 * v (rot (-k) i)
  left_inv := by
    intro v
    funext i
    change (d (rot (-k) i) : F) ^ 10 * (d (rot (-k) i) * v (rot k (rot (-k) i))) = v i
    have h := counting_rot_cancel (-k) i
    rw [neg_neg] at h
    rw [h, ← mul_assoc, counting_inverse, one_mul]
  right_inv := by
    intro v
    funext i
    change (d i : F) * ((d (rot (-k) (rot k i)) : F) ^ 10 * v (rot (-k) (rot k i))) = v i
    rw [counting_rot_cancel, ← mul_assoc, mul_comm (d i : F) ((d i : F) ^ 10),
      counting_inverse, one_mul]
  map_add' := by
    intro v u
    funext i
    exact mul_add (d i : F) (v (rot k i)) (u (rot k i))
  map_smul' := by
    intro c v
    funext i
    exact mul_left_comm (d i : F) c (v (rot k i))

private theorem counting_unique {k l : Fin 5} {d e : CountingData}
    (h : countingMap k d = countingMap l e) : k = l ∧ d = e := by
  have hd : d = e := by
    funext i
    apply Subtype.ext
    have hi := congrArg (fun y : G => y (fun _ => 1) i) h
    change (d i : F) * 1 = (e i : F) * 1 at hi
    simpa using hi
  subst e
  refine ⟨?_, rfl⟩
  have hr : ∀ (a b : Fin 5), rot a 0 = rot b 0 → a = b := by decide +kernel
  apply hr
  by_contra he
  let v : V := fun j => if j = rot k 0 then 1 else 0
  have hi := congrArg (fun y : G => y v 0) h
  change (d 0 : F) * v (rot k 0) = (d 0 : F) * v (rot l 0) at hi
  exact counting_nonzero (d 0) (by simpa [v, Ne.symm he] using hi)

private def countingMono (p : Fin 5 × CountingData) : {y : G // Monomial y} :=
  ⟨countingMap p.1 p.2, p.1, fun i => p.2 i, fun i => (p.2 i).property, fun _ _ => rfl⟩

private def countingDiag (d : CountingData) : {y : G // Diagonal y} :=
  ⟨countingMap 0 d, fun i => d i, fun i => (d i).property, fun _ _ => rfl⟩

private theorem counting_mono_bijective : Function.Bijective countingMono := by
  constructor
  · intro p q h
    have hh := counting_unique (k := p.1) (l := q.1) (d := p.2) (e := q.2)
      (congrArg Subtype.val h)
    exact Prod.ext hh.1 hh.2
  · rintro ⟨y, k, d, hd, hy⟩
    refine ⟨(k, fun i => ⟨d i, hd i⟩), Subtype.ext ?_⟩
    apply LinearEquiv.ext
    intro v
    funext i
    exact (hy v i).symm

private theorem counting_diag_bijective : Function.Bijective countingDiag := by
  constructor
  · intro d e h
    exact (counting_unique (k := 0) (l := 0) (d := d) (e := e) (congrArg Subtype.val h)).2
  · rintro ⟨y, d, hd, hy⟩
    refine ⟨fun i => ⟨d i, hd i⟩, Subtype.ext ?_⟩
    apply LinearEquiv.ext
    intro v
    funext i
    exact (hy v i).symm

private theorem counting_weight_card : Nat.card CountingWeight = 11 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem counting_data_card : Nat.card CountingData = 11 ^ 6 := by
  rw [Nat.card_fun, Nat.card_fin, counting_weight_card]

theorem card_monomial : Nat.card {y : G // Monomial y} = 5 * 11 ^ 6 := by
  rw [← Nat.card_congr (Equiv.ofBijective countingMono counting_mono_bijective),
    Nat.card_prod, Nat.card_fin, counting_data_card]

theorem card_diagonal : Nat.card {y : G // Diagonal y} = 11 ^ 6 := by
  rw [← Nat.card_congr (Equiv.ofBijective countingDiag counting_diag_bijective), counting_data_card]

end K1745
