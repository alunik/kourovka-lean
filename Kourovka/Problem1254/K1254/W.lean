import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Lattice

/-! The group of shifts with arbitrary real-valued fibres, in additive notation. -/

noncomputable section

namespace K1254

@[ext] structure W where
  r : ℝ
  f : ℝ → ℝ

namespace W

instance : Zero W := ⟨⟨0, fun _ => 0⟩⟩
instance : Add W := ⟨fun x y => ⟨x.r + y.r, fun t => x.f t + y.f (t + x.r)⟩⟩
instance : Neg W := ⟨fun x => ⟨-x.r, fun t => -x.f (t - x.r)⟩⟩

@[simp] theorem r_zero : (0 : W).r = 0 := rfl
@[simp] theorem f_zero (t : ℝ) : (0 : W).f t = 0 := rfl
@[simp] theorem r_add (x y : W) : (x + y).r = x.r + y.r := rfl
@[simp] theorem f_add (x y : W) (t : ℝ) :
    (x + y).f t = x.f t + y.f (t + x.r) := rfl
@[simp] theorem r_neg (x : W) : (-x).r = -x.r := rfl
@[simp] theorem f_neg (x : W) (t : ℝ) : (-x).f t = -x.f (t - x.r) := rfl

instance : AddGroup W where
  add_assoc x y z := by
    apply W.ext
    · simp [add_assoc]
    · funext t
      simp [add_assoc]
  zero_add x := by
    apply W.ext
    · simp
    · funext t
      simp
  add_zero x := by
    apply W.ext
    · simp
    · funext t
      simp
  neg_add_cancel x := by
    apply W.ext
    · simp
    · funext t
      simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : LE W := ⟨fun x y => x.r < y.r ∨ (x.r = y.r ∧ ∀ t, x.f t ≤ y.f t)⟩

variable {x y z : W}

theorem le_iff : x ≤ y ↔ x.r < y.r ∨ (x.r = y.r ∧ ∀ t, x.f t ≤ y.f t) := Iff.rfl

theorem r_le (h : x ≤ y) : x.r ≤ y.r :=
  (le_iff.mp h).elim le_of_lt (fun h' => h'.1.le)

theorem f_le (h : x ≤ y) (e : x.r = y.r) (t : ℝ) : x.f t ≤ y.f t :=
  ((le_iff.mp h).resolve_left (not_lt_of_ge e.ge)).2 t

private theorem le_of (hr : x.r ≤ y.r) (hf : x.r = y.r → ∀ t, x.f t ≤ y.f t) : x ≤ y :=
  le_iff.mpr (hr.lt_or_eq.imp_right fun h => ⟨h, hf h⟩)

instance : PartialOrder W where
  le_refl x := le_iff.mpr (.inr ⟨rfl, fun _ => le_rfl⟩)
  le_trans x y z h k := by
    apply le_of ((r_le h).trans (r_le k))
    intro e t
    have exy := (r_le h).antisymm ((r_le k).trans e.ge)
    exact (f_le h exy t).trans (f_le k (exy.symm.trans e) t)
  le_antisymm x y h k := by
    have e := (r_le h).antisymm (r_le k)
    exact W.ext e (funext fun t => (f_le h e t).antisymm (f_le k e.symm t))

instance : AddLeftMono W where
  elim a x y h := by
    apply le_of (add_le_add_right (r_le h) a.r)
    intro e t
    exact add_le_add_right (f_le h (add_left_cancel e) (t + a.r)) _

instance : AddRightMono W where
  elim a x y h := by
    change x + a ≤ y + a
    apply le_of (add_le_add_left (r_le h) a.r)
    intro e t
    have hr : x.r = y.r := add_right_cancel e
    simpa only [f_add, hr] using add_le_add_left (f_le h hr t) (a.f (t + y.r))

private def joinW (x y : W) : W :=
  ⟨x.r ⊔ y.r, fun t =>
    if x.r < y.r then y.f t else if y.r < x.r then x.f t else x.f t ⊔ y.f t⟩

private def meetW (x y : W) : W :=
  ⟨x.r ⊓ y.r, fun t =>
    if x.r < y.r then x.f t else if y.r < x.r then y.f t else x.f t ⊓ y.f t⟩

private theorem joinW_le (hx : x ≤ z) (hy : y ≤ z) : joinW x y ≤ z := by
  apply le_of (sup_le (r_le hx) (r_le hy))
  change x.r ⊔ y.r = z.r → _
  intro e t
  rcases lt_trichotomy x.r y.r with h|h|h
  · rw [sup_of_le_right h.le] at e
    simpa only [joinW, if_pos h] using f_le hy e t
  · rw [h, sup_idem] at e
    simpa only [joinW, h, lt_self_iff_false, if_false] using
      sup_le (f_le hx (h.trans e) t) (f_le hy e t)
  · rw [sup_of_le_left h.le] at e
    simpa only [joinW, if_neg h.not_gt, if_pos h] using f_le hx e t

private theorem le_meetW (hx : z ≤ x) (hy : z ≤ y) : z ≤ meetW x y := by
  apply le_of (le_inf (r_le hx) (r_le hy))
  change z.r = x.r ⊓ y.r → _
  intro e t
  rcases lt_trichotomy x.r y.r with h|h|h
  · rw [inf_of_le_left h.le] at e
    simpa only [meetW, if_pos h] using f_le hx e t
  · rw [h, inf_idem] at e
    simpa only [meetW, h, lt_self_iff_false, if_false] using
      le_inf (f_le hx (e.trans h.symm) t) (f_le hy e t)
  · rw [inf_of_le_right h.le] at e
    simpa only [meetW, if_neg h.not_gt, if_pos h] using f_le hy e t

instance : Lattice W where
  sup := joinW
  inf := meetW
  le_sup_left x y := by
    apply le_of le_sup_left
    intro e t
    have h : y.r ≤ x.r := le_sup_right.trans e.ge
    simp only [joinW, if_neg h.not_gt]
    split
    · exact le_rfl
    · exact le_sup_left
  le_sup_right x y := by
    apply le_of le_sup_right
    intro e t
    have h : x.r ≤ y.r := le_sup_left.trans e.ge
    simp only [joinW, if_neg h.not_gt]
    split
    · exact le_rfl
    · exact le_sup_right
  sup_le _ _ _ := joinW_le
  inf_le_left x y := by
    apply le_of inf_le_left
    intro e t
    have h : x.r ≤ y.r := e.ge.trans inf_le_right
    simp only [meetW, if_neg h.not_gt]
    split
    · exact le_rfl
    · exact inf_le_left
  inf_le_right x y := by
    apply le_of inf_le_right
    intro e t
    have h : y.r ≤ x.r := e.ge.trans inf_le_left
    simp only [meetW, if_neg h.not_gt]
    split
    · exact le_rfl
    · exact inf_le_right
  le_inf _ _ _ := le_meetW

@[simp] theorem r_sup (x y : W) : (x ⊔ y).r = x.r ⊔ y.r := rfl
@[simp] theorem f_sup (x y : W) (t : ℝ) :
    (x ⊔ y).f t =
      if x.r < y.r then y.f t else if y.r < x.r then x.f t else x.f t ⊔ y.f t := rfl
@[simp] theorem r_inf (x y : W) : (x ⊓ y).r = x.r ⊓ y.r := rfl
@[simp] theorem f_inf (x y : W) (t : ℝ) :
    (x ⊓ y).f t =
      if x.r < y.r then x.f t else if y.r < x.r then y.f t else x.f t ⊓ y.f t := rfl

theorem swap (u v : W) (hu : 0 ≤ u) (hv : 0 ≤ v) : u + v ≤ v + v + (u + u) := by
  have h₁ : 0 ≤ u.r := r_le hu
  have h₂ : 0 ≤ v.r := r_le hv
  rcases (add_nonneg h₁ h₂).eq_or_lt with h|h
  · have eu : u.r = 0 := le_antisymm ((le_add_of_nonneg_right h₂).trans h.ge) h₁
    have ev : v.r = 0 := le_antisymm ((le_add_of_nonneg_left h₁).trans h.ge) h₂
    have e : u + v = v + u := by
      apply W.ext
      · simp [eu, ev]
      · funext t
        simp [eu, ev, add_comm]
    rw [e]
    exact add_le_add (le_add_of_nonneg_right hv) (le_add_of_nonneg_right hu)
  · apply le_iff.mpr
    left
    simp only [r_add]
    calc
      u.r + v.r < u.r + v.r + (u.r + v.r) := lt_add_of_pos_right _ h
      _ = v.r + v.r + (u.r + u.r) := by ac_rfl

end W

end K1254
