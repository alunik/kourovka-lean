import K228.AlignQuot

namespace K228.Alignment

universe u

/-- Every strictly positive element has powers cofinal in the order. -/
def Arch (Q : Type u) [Group Q] [LinearOrder Q] : Prop :=
  ∀ t : Q, 1 < t → ∀ a : Q, ∃ n : ℕ, a < t ^ n

variable {Q : Type u} [Group Q] [LinearOrder Q] [MulLeftMono Q] [MulRightMono Q]

omit [MulLeftMono Q] [MulRightMono Q] in
lemma Arch.floor (H : Arch Q) {t a : Q} (ht : 1 < t) (ha : 1 ≤ a) :
    ∃ m : ℕ, t ^ m ≤ a ∧ a < t ^ (m+1) := by
  obtain h := H t ht a
  have hpos : 0 < Nat.find h := (Nat.find_pos h).mpr (by simpa using ha)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  refine ⟨m, le_of_not_gt (Nat.find_min h (by rw [hm]; exact Nat.lt_succ_self m)), ?_⟩
  have hs := Nat.find_spec h
  rw [hm] at hs
  exact hs

omit [MulLeftMono Q] in
private lemma Arch.discrete (H : Arch Q) {t : Q} (ht : 1 < t)
    (hmin : ∀ b, 1 < b → t ≤ b) {a : Q} (ha : 1 ≤ a) : ∃ m : ℕ, a = t ^ m := by
  obtain ⟨m, hlo, hhi⟩ := H.floor ht ha
  refine ⟨m, le_antisymm (le_of_not_gt ?_) hlo⟩
  intro h
  have h' : 1 < a * (t ^ m)⁻¹ := lt_mul_inv_iff_mul_lt.mpr (by simpa using h)
  apply (not_lt_of_ge (hmin _ h'))
  rw [mul_inv_lt_iff_lt_mul, ← pow_succ']
  exact hhi

private lemma Arch.posComm (H : Arch Q) {a b : Q} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a * b ≤ b * a := by
  by_contra! h
  let d := (a * b) * (b * a)⁻¹
  have hd : 1 < d := lt_mul_inv_iff_mul_lt.mpr (by simpa using h)
  by_cases hmin : ∀ e, 1 < e → d ≤ e
  · obtain ⟨m, hm⟩ := H.discrete hd hmin ha
    obtain ⟨n, hn⟩ := H.discrete hd hmin hb
    rw [hm, hn, ((Commute.refl d).pow_pow m n).eq] at h
    exact lt_irrefl _ h
  push Not at hmin
  obtain ⟨e, he, hed⟩ := hmin
  let t := min (d * e⁻¹) e
  have ht : 1 < t := lt_min (lt_mul_inv_iff_mul_lt.mpr (by simpa using hed)) he
  have htd : t ^ 2 ≤ d := by
    rw [pow_two]
    exact (mul_le_mul' (min_le_left _ _) (min_le_right _ _)).trans_eq
      (inv_mul_cancel_right d e)
  obtain ⟨m, hml, hmh⟩ := H.floor ht ha
  obtain ⟨n, hnl, hnh⟩ := H.floor ht hb
  have bad : a * b < a * b := calc
    a * b < t ^ (m+1) * t ^ (n+1) := mul_lt_mul_of_lt_of_le hmh hnh.le
    _ = t ^ 2 * (t ^ n * t ^ m) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ d * (b * a) := mul_le_mul' htd (mul_le_mul' hnl hml)
    _ = a * b := inv_mul_cancel_right _ _
  exact lt_irrefl _ bad

/-- Elementary proof of commutativity using consecutive powers as bounds. -/
lemma Arch.comm (H : Arch Q) (a b : Q) : a * b = b * a := by
  have pos {x y : Q} (hx : 1 ≤ x) (hy : 1 ≤ y) : Commute x y :=
    le_antisymm (H.posComm hx hy) (H.posComm hy hx)
  have aux {x : Q} (hx : 1 ≤ x) (y : Q) : Commute x y := by
    rcases le_total 1 y with hy | hy
    · exact pos hx hy
    · simpa using (pos hx (one_le_inv'.mpr hy)).inv_right
  rcases le_total 1 a with ha | ha
  · exact (aux ha b).eq
  · simpa using ((aux (one_le_inv'.mpr ha) b).inv_left).eq

variable {C : Type u} [Group C]

/-- The order test is on images under π. In particular f or g may act by the
trivial endomorphism on the quotient. -/
lemma Arch.swap_le (H : Arch Q) (π : C →* Q) (f g : C →* C)
    (hf : ∀ x y, π x ≤ π y → π (f x) ≤ π (f y))
    (hg : ∀ x y, π x ≤ π y → π (g x) ≤ π (g y))
    {a : C} (ha : 1 < π a) : π (f (g a)) ≤ π (g (f a)) := by
  by_contra! h
  let p := π (f a)
  let q := π (g a)
  let r := π (f (g a))
  let s := π (g (f a))
  have hp : 1 ≤ p := by simpa [p] using hf 1 a (by simpa using ha.le)
  have hq : 1 ≤ q := by simpa [q] using hg 1 a (by simpa using ha.le)
  have hrs : 1 < r * s⁻¹ := lt_mul_inv_iff_mul_lt.mpr (by simpa [r,s] using h)
  obtain ⟨N, hN⟩ := H _ hrs (p * q)
  have hN0 : N ≠ 0 := by
    intro he
    rw [he, pow_zero] at hN
    exact (not_lt_of_ge (one_le_mul hp hq)) hN
  have hc : Commute r s⁻¹ := H.comm _ _
  rw [hc.mul_pow, inv_pow, lt_mul_inv_iff_mul_lt] at hN
  obtain ⟨m, hml, hmh⟩ := H.floor ha (one_le_pow_of_one_le' hp N)
  obtain ⟨n, hnl, hnh⟩ := H.floor ha (one_le_pow_of_one_le' hq N)
  have hr : r ^ N ≤ p ^ (n+1) := by
    have he := hf ((g a) ^ N) (a ^ (n+1)) (by simpa only [map_pow] using hnh.le)
    simpa only [map_pow] using he
  have hs : q ^ m ≤ s ^ N := by
    have he := hg (a ^ m) ((f a) ^ N) (by simpa only [map_pow] using hml)
    simpa only [map_pow] using he
  have hm : p * q ^ (m+1) < p * p ^ n := calc
    p * q ^ (m+1) = p * q * q ^ m := by rw [pow_succ', mul_assoc]
    _ ≤ p * q * s ^ N := mul_le_mul_right hs _
    _ < r ^ N := hN
    _ ≤ p * p ^ n := by rw [← pow_succ']; exact hr
  have bad := pow_lt_pow_left' hN0 ((mul_lt_mul_iff_left p).mp hm)
  have rev : (p ^ n) ^ N ≤ (q ^ (m+1)) ^ N := calc
    (p ^ n) ^ N = (p ^ N) ^ n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (π a ^ (m+1)) ^ n := pow_le_pow_left' hmh.le _
    _ = (π a ^ n) ^ (m+1) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (q ^ N) ^ (m+1) := pow_le_pow_left' hnl _
    _ = (q ^ (m+1)) ^ N := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  exact (not_lt_of_ge rev) bad

end K228.Alignment
