import Mathlib

/-! Normalize the grid on the completed line. A fundamental domain of
the translations first gives an arbitrary translation coordinate. Taking
its odd part for the lifted reflection handles both generators at once. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation
open Set

structure Shifts where
  T : ℤ → ℝ ≃o ℝ
  unit : ∀ x, T 0 x = x
  prod : ∀ n m x, T (n+m) x = T n (T m x)
  π : ℝ → ℝ
  mono : Monotone π
  proj : ∀ n x, π (T n x) = π x + n / 2

namespace Shifts
variable (D : Shifts)

theorem below {x y : ℝ} (h : D.π x < D.π y) : x < y :=
  lt_of_not_ge fun k => h.not_ge (D.mono k)

theorem strict (x : ℝ) : StrictMono fun n => D.T n x := by
  intro m n h
  apply D.below
  rw [D.proj,D.proj]
  have e : (m:ℝ) < n := by exact_mod_cast h
  linarith

theorem pos : 0 < D.T 1 0 := by
  simpa only [D.unit] using D.strict 0 (show (0 : ℤ) < 1 by decide)

theorem partition (x : ℝ) : ∃ n : ℤ, D.T n 0 ≤ x ∧ x < D.T (n+1) 0 := by
  let n := ⌊2 * (D.π x - D.π 0)⌋
  have h₁ : (n:ℝ) ≤ 2 * (D.π x - D.π 0) := Int.floor_le _
  have h₂ : 2 * (D.π x - D.π 0) < (n:ℝ) + 1 := Int.lt_floor_add_one _
  rcases le_or_gt (D.T n 0) x with a | a
  · refine ⟨n,a,D.below ?_⟩
    rw [D.proj]; push_cast; linarith
  · refine ⟨n-1,(D.below ?_).le,by rw [sub_add_cancel]; exact a⟩
    rw [D.proj]; push_cast; linarith

abbrev Cell := Set.Ico (0:ℝ) (D.T 1 0)
abbrev Labels := ℤ ×ₗ D.Cell

def place (i : D.Labels) : ℝ := D.T (ofLex i).1 (ofLex i).2.val
def value (i : D.Labels) : ℝ :=
  ((ofLex i).1 : ℝ) / 2 + ((ofLex i).2.val / D.T 1 0) / 2

theorem place_onto : Function.Surjective D.place := by
  intro x
  obtain ⟨n,l,r⟩ := D.partition x
  have h : (D.T n).symm x ∈ Ico 0 (D.T 1 0) := by
    rw [D.prod] at r
    exact ⟨(D.T n).le_symm_apply.mpr l,(D.T n).symm_apply_lt.mpr r⟩
  exact ⟨toLex (n,⟨_,h⟩),(D.T n).apply_symm_apply x⟩

theorem place_strict : StrictMono D.place := by
  intro a b h
  rcases Prod.Lex.lt_iff.mp h with h | ⟨e,h⟩
  · have m : (ofLex a).1 + 1 ≤ (ofLex b).1 := h
    have r := (D.T (ofLex a).1).strictMono (ofLex a).2.property.2
    rw [← D.prod] at r
    exact r.trans_le (((D.strict 0).monotone m).trans
      ((D.T (ofLex b).1).monotone (ofLex b).2.property.1))
  · unfold place
    rw [e]
    exact (D.T _).strictMono h

theorem value_strict : StrictMono D.value := by
  intro a b h
  rcases Prod.Lex.lt_iff.mp h with h | ⟨e,h⟩
  · have m : (ofLex a).1 + 1 ≤ (ofLex b).1 := h
    have e : ((ofLex a).1 : ℝ) + 1 ≤ (ofLex b).1 := by exact_mod_cast m
    have l := div_nonneg (ofLex b).2.property.1 D.pos.le
    have r := (div_lt_one D.pos).mpr (ofLex a).2.property.2
    unfold value
    linarith
  · unfold value
    rw [e]
    exact add_lt_add_right (div_lt_div_of_pos_right (div_lt_div_of_pos_right (show (ofLex a).2.val < (ofLex b).2.val from h) D.pos)
      (by norm_num)) _

theorem value_onto : Function.Surjective D.value := by
  intro x
  let n := ⌊2*x⌋
  have l : (n:ℝ) ≤ 2*x := Int.floor_le _
  have r : 2*x < (n:ℝ)+1 := Int.lt_floor_add_one _
  have h : (2*x-n)*D.T 1 0 ∈ Ico 0 (D.T 1 0) := by
    exact ⟨mul_nonneg (sub_nonneg.mpr l) D.pos.le,
      mul_lt_of_lt_one_left D.pos (by linarith)⟩
  refine ⟨toLex (n,⟨_,h⟩),?_⟩
  change (n:ℝ)/2+((2*x-n)*D.T 1 0/D.T 1 0)/2=x
  rw [mul_div_cancel_right₀ _ D.pos.ne']; ring

def src : D.Labels ≃o ℝ :=
  OrderIso.ofSurjective (OrderEmbedding.ofStrictMono _ D.place_strict) D.place_onto

def dst : D.Labels ≃o ℝ :=
  OrderIso.ofSurjective (OrderEmbedding.ofStrictMono _ D.value_strict) D.value_onto

def coord : ℝ ≃o ℝ := D.src.symm.trans D.dst

theorem coord_at (i : D.Labels) : D.coord (D.place i) = D.value i := by
  change D.dst (D.src.symm (D.src i)) = D.dst i
  rw [OrderIso.symm_apply_apply]

theorem coord_shift (n : ℤ) (x : ℝ) : D.coord (D.T n x) = D.coord x + n/2 := by
  obtain ⟨i,rfl⟩ := D.place_onto x
  let j : D.Labels := toLex (n + (ofLex i).1, (ofLex i).2)
  have h : D.T n (D.place i) = D.place j := (D.prod _ _ _).symm
  rw [h,D.coord_at,D.coord_at]
  change ((↑(n + (ofLex i).1) : ℝ)/2 + ((ofLex i).2.val / D.T 1 0) / 2) = _
  unfold value
  push_cast; ring

theorem normalize (R : ℝ → ℝ) (ha : StrictAnti R) (hr : ∀ x, R (R x) = x)
    (hc : ∀ n x, R (D.T n x) = D.T (-n) (R x)) :
    ∃ H : ℝ ≃o ℝ, (∀ n x, H (D.T n x) = H x + n / 2) ∧ (∀ x, H (R x) = -H x) := by
  let u := fun x => (D.coord x - D.coord (R x)) / 2
  have hs : StrictMono u := by
    intro x y h
    have l := D.coord.strictMono h
    have r := D.coord.strictMono (ha h)
    unfold u; linarith
  have hv (n : ℤ) (x : ℝ) : u (D.T n x) = u x + n/2 := by
    unfold u
    rw [hc,D.coord_shift,D.coord_shift]
    push_cast; ring
  have hk (x : ℝ) : u (R x) = -u x := by
    unfold u; rw [hr]; ring
  have hc' : Continuous R := by
    have hm : Monotone (fun t => -R t) := fun _ _ h => neg_le_neg (ha.antitone h)
    have hu := hm.continuous_of_surjective (fun x => ⟨R (-x),by simp [hr]⟩)
    simpa using hu.neg
  have hu : Continuous u := (D.coord.continuous.sub
    (D.coord.continuous.comp hc')).div_const _
  have onto : Function.Surjective u := by
    intro x
    let n := ⌊2*(x-u 0)⌋
    have l : (n:ℝ) ≤ 2*(x-u 0) := Int.floor_le _
    have r : 2*(x-u 0) < (n:ℝ)+1 := Int.lt_floor_add_one _
    have h : x ∈ Icc (u (D.T n 0)) (u (D.T (n+1) 0)) := by
      rw [hv,hv]
      push_cast; constructor <;> linarith
    exact intermediate_value_univ _ _ hu h
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofStrictMono _ hs) onto,hv,hk⟩

end Shifts
#print axioms Shifts.normalize
end K2180.Inflation
