import K1618.Seq

/-! Colexicographic order on the layers. Right translation always preserves it.
For the tower we pull it back along inversion to get a left order. -/
noncomputable section
namespace K1618.Seq

variable {Q A B : Type} [Group Q] [AddCommGroup A] [AddCommGroup B]
  {S : Stage Q A} {D : Step S B} {ι : Type}
  [Semiring ι] [LinearOrder ι] [IsStrictOrderedRing ι]

theorem tail_congr_of_lt {a b : Seq D ι} {i : ι}
    (h : ∀ j, i < j → a.val j = b.val j) :
    tail D (i+1) a = tail D (i+1) b := by
  apply S.coord.injective
  ext n
  rw [tail_apply, tail_apply, h]
  exact lt_of_lt_of_le (lt_add_one i) (le_add_of_nonneg_right (Nat.cast_nonneg _))

variable [LinearOrder B]

instance natOrder : LinearOrder (Seq D ℕ) :=
  LinearOrder.lift' (fun a : Seq D ℕ => toColex (a⁻¹).val)
    (fun _ _ h => inv_injective ((equiv D ℕ).injective h))

instance intOrder : LinearOrder (Seq D ℤ) :=
  LinearOrder.lift' (fun a : Seq D ℤ => toColex a.val)
    (fun _ _ h => (equiv D ℤ).injective h)

variable [IsOrderedAddMonoid B]

private theorem colex_right {a b : Seq D ι} (x : Seq D ι)
    (h : toColex a.val < toColex b.val) :
    toColex (a*x).val < toColex (b*x).val := by
  obtain ⟨i, he, hi⟩ := Finsupp.Colex.lt_iff.mp h
  change ∀ j, i < j → a.val j = b.val j at he
  change a.val i < b.val i at hi
  apply Finsupp.Colex.lt_iff.mpr
  refine ⟨i, ?_, ?_⟩
  · intro j hj
    change (a*x).val j = (b*x).val j
    rw [mul_apply, mul_apply, he _ hj, tail_congr_of_lt (a := a) (b := b)
      (fun k hk => he k (lt_trans hj hk))]
  · change (a*x).val i < (b*x).val i
    rw [mul_apply, mul_apply, tail_congr_of_lt he]
    exact add_lt_add_left hi _

instance natMulLeftMono : MulLeftMono (Seq D ℕ) := by
  constructor
  intro x a b h
  obtain h | h := h.lt_or_eq
  · apply le_of_lt
    change toColex ((x*a)⁻¹).val < toColex ((x*b)⁻¹).val
    rw [mul_inv_rev, mul_inv_rev]
    exact colex_right (a := a⁻¹) (b := b⁻¹) x⁻¹ h
  · exact h ▸ le_rfl

instance intMulRightMono : MulRightMono (Seq D ℤ) := by
  constructor
  intro x a b h
  obtain h | h := h.lt_or_eq
  · exact le_of_lt (colex_right (a := a) (b := b) x h)
  · exact h ▸ le_rfl

theorem mulLeftMono (D : Step S B) (hm : ∀ q, StrictMono (D.act q)) :
    MulLeftMono (Seq D ℤ) := by
  constructor
  intro x a b h
  obtain h | h := h.lt_or_eq
  · apply le_of_lt
    change toColex a.val < toColex b.val at h
    obtain ⟨i, he, hi⟩ := Finsupp.Colex.lt_iff.mp h
    change ∀ j, i < j → a.val j = b.val j at he
    change a.val i < b.val i at hi
    change toColex (x*a).val < toColex (x*b).val
    apply Finsupp.Colex.lt_iff.mpr
    refine ⟨i, ?_, ?_⟩
    · intro j hj
      change (x*a).val j = (x*b).val j
      rw [mul_apply, mul_apply, he _ hj]
    · change (x*a).val i < (x*b).val i
      rw [mul_apply, mul_apply]
      exact add_lt_add_right (hm _ hi) _
  · exact h ▸ le_rfl

end K1618.Seq
