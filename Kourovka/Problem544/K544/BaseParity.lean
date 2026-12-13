import K544.Common

/-!
Fibre sums and the parity test.  We represent a symmetric function on the pairs
by a function u on the whole fibre, via a ↦ u(a) + u(ad).  The fibre sum of
u is independent of this representation, by pairing the terms of the difference.
-/

noncomputable section
open scoped Classical
namespace K544.Base

variable {k : ℕ} {H : Type} [Group H] (A : Actor k H)

abbrev Lamps (H : Type) := H → ZMod 2

theorem twice (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x

theorem bit_sq (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

theorem d_sq : A.d * A.d = 1 := A.invol _ A.dk

theorem direction_twice (x : D k) : x + x = 0 := by
  ext i <;> exact twice _

theorem π_mul (a b : H) : (A.π (a*b)).toAdd = (A.π a).toAdd + (A.π b).toAdd := by
  rw [map_mul]
  rfl

theorem π_inv (a : H) : (A.π a⁻¹).toAdd = (A.π a).toAdd := by
  apply add_right_cancel (b := (A.π a).toAdd)
  rw [direction_twice, ← π_mul, inv_mul_cancel, map_one]
  rfl

def shift (h : H) (u : Lamps H) : Lamps H := fun a => u (h⁻¹ * a)

def paired (u : Lamps H) : Lamps H := fun a => u a + u (a * A.d)

theorem paired_add (u v : Lamps H) : paired A (u + v) = paired A u + paired A v := by
  funext a
  simp only [paired, Pi.add_apply]
  ac_rfl

theorem paired_shift (h : H) (u : Lamps H) :
    paired A (shift h u) = shift h (paired A u) := by
  funext a
  simp only [paired, shift, mul_assoc]

variable [Fintype H]

def fibre (u : Lamps H) (x : D k) : ZMod 2 :=
  ∑ a : H, if (A.π a).toAdd = x then u a else 0

theorem fibre_add (u v : Lamps H) : fibre A (u + v) = fibre A u + fibre A v := by
  funext x
  simp only [fibre, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  split <;> simp

theorem fibre_zero : fibre A 0 = 0 := by
  funext x
  simp [fibre]

theorem fibre_shift (h : H) (u : Lamps H) (x : D k) :
    fibre A (shift h u) x = fibre A u (x + (A.π h).toAdd) := by
  unfold fibre
  refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ ?_
  intro a
  have he : Equiv.mulLeft h⁻¹ a = h⁻¹ * a := rfl
  simp only [he, π_mul, π_inv, shift,
    add_comm x (A.π h).toAdd, add_right_inj]

def point (H : Type) [Group H] : Lamps H := fun a => if a = 1 then 1 else 0

theorem fibre_point (x : D k) :
    fibre A (point H) x = if x = 0 then 1 else 0 := by
  unfold fibre
  rw [Finset.sum_eq_single 1]
  · simp only [point, ite_true, map_one]
    change (if (0 : D k) = x then (1 : ZMod 2) else 0) = _
    simp only [show (0 : D k) = x ↔ x = 0 from eq_comm]
  · intro a _ ha
    simp [point, ha]
  · simp

/-- An invariant function has sum zero along the fibres of a fixed-point-free
translation by an involution in the kernel. -/
theorem fibre_invariant (u : Lamps H) (h : H) (hk : A.π h = 1) (hn : h ≠ 1)
    (hi : ∀ a, u (h*a) = u a) : fibre A u = 0 := by
  funext x
  unfold fibre
  refine Finset.sum_ninvolution (fun a => h*a) ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · intro a
    simp only [hi, map_mul, hk, one_mul, twice]
  · intro a _ hf
    exact hn (mul_right_cancel (hf.trans (one_mul a).symm))
  · intro a
    rw [← mul_assoc, A.invol h hk, one_mul]

/-- Two orientations of the same function have the same parity. -/
theorem fibre_of_paired_eq {u v : Lamps H} (he : paired A u = paired A v) :
    fibre A u = fibre A v := by
  have inv : ∀ a, (u + v) (A.d * a) = (u + v) a := by
    intro a
    have hh : paired A (u + v) a = 0 := by
      rw [paired_add, he, Pi.add_apply, twice]
    unfold paired at hh
    rw [A.cent _ A.dk, ← ZMod.neg_eq_self_mod_two ((u+v) a)]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hh)
  have hz := fibre_invariant A (u + v) A.d A.dk A.dn inv
  rw [fibre_add] at hz
  funext x
  have h := congrFun hz x
  simp only [Pi.add_apply, Pi.zero_apply, add_eq_zero_iff_eq_neg, ZMod.neg_eq_self_mod_two] at h
  exact h

def halfCross (u : Lamps H) (h : H) : Lamps H :=
  fun a => u a * u (h * (a * A.d))

omit [Fintype H] in
theorem halfCross_d (u : Lamps H) : halfCross A u A.d = u := by
  funext a
  unfold halfCross
  rw [A.cent _ A.dk, mul_assoc, d_sq, mul_one, bit_sq]

theorem fibre_halfCross_off (u : Lamps H) (h : H) (hk : A.π h = 1) (hne : h ≠ A.d) :
    fibre A (halfCross A u h) = 0 := by
  have ha : A.π (h*A.d) = 1 := by rw [map_mul, hk, A.dk, one_mul]
  have hn : h*A.d ≠ 1 := by
    intro e
    exact hne ((eq_inv_of_mul_eq_one_left e).trans (inv_eq_of_mul_eq_one_right (d_sq A)))
  have he : halfCross A u h = fun a => u a * u ((h*A.d)*a) := by
    funext a
    unfold halfCross
    rw [mul_assoc, A.cent _ A.dk]
  rw [he]
  apply fibre_invariant A _ (h*A.d) ha hn
  intro a
  rw [← mul_assoc, A.invol _ ha, one_mul, mul_comm]

theorem fibre_halfCross_ne (u : Lamps H) (h : H) (hk : A.π h = 1) :
    fibre A (halfCross A u h) ≠ 0 ↔ h = A.d ∧ fibre A u ≠ 0 := by
  by_cases e : h = A.d
  · simp [e, halfCross_d]
  · simp [e, fibre_halfCross_off A u h hk e]

end K544.Base
