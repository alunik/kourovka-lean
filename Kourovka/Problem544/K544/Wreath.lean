import K544.Common

/-! The full regular wreath product with a cyclic group of order three.
Its base consists of all functions on the acting group. -/

namespace K544
namespace WreathModel

@[ext] structure Element (H : Type) where
  base : H → ZMod 3
  actor : H

variable {H K : Type} [Group H] [Group K]

instance : Mul (Element H) where
  mul a b := ⟨fun y => a.base y + b.base (a.actor⁻¹ * y), a.actor * b.actor⟩

instance : One (Element H) where
  one := ⟨fun _ => 0, 1⟩

instance : Inv (Element H) where
  inv a := ⟨fun y => -a.base (a.actor * y), a.actor⁻¹⟩

@[simp] theorem mul_base (a b : Element H) (y : H) :
    (a * b).base y = a.base y + b.base (a.actor⁻¹ * y) := rfl

@[simp] theorem mul_actor (a b : Element H) : (a * b).actor = a.actor * b.actor := rfl
@[simp] theorem one_base (y : H) : (1 : Element H).base y = 0 := rfl
@[simp] theorem one_actor : (1 : Element H).actor = 1 := rfl

@[simp] theorem inv_base (a : Element H) (y : H) :
    a⁻¹.base y = -a.base (a.actor * y) := rfl

@[simp] theorem inv_actor (a : Element H) : a⁻¹.actor = a.actor⁻¹ := rfl

instance : Group (Element H) where
  mul_assoc a b c := Element.ext (by funext y; simp [mul_assoc, add_assoc]) (mul_assoc _ _ _)
  one_mul a := Element.ext (by funext y; simp) (one_mul _)
  mul_one a := Element.ext (by funext y; simp) (mul_one _)
  inv_mul_cancel a := Element.ext (by funext y; simp) (inv_mul_cancel _)

def project (H : Type) [Group H] : Element H →* H where
  toFun := Element.actor
  map_one' := rfl
  map_mul' _ _ := rfl

theorem ker_comm (a b : Element H) (ha : a.actor = 1) (hb : b.actor = 1) :
    a * b = b * a := by
  apply Element.ext
  · funext y
    simp [ha, hb, add_comm]
  · simp [ha, hb]

theorem ker_cube (a : Element H) (ha : a.actor = 1) : a ^ 3 = 1 := by
  rw [pow_succ, pow_two]
  apply Element.ext
  · funext y
    simp only [mul_base, mul_actor, one_base, ha, one_mul, inv_one]
    rw [← two_mul, ← add_one_mul, show (2 : ZMod 3) + 1 = 0 by decide, zero_mul]
  · simp [ha]

theorem commute_of_cmt_one {G : Type} [Group G] {x a : G} (h : cmt x a = 1) :
    x * a = a * x := by
  rwa [cmt, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h

/-- Commuting with a base element forces its function to be fixed under translation. -/
theorem fixed {x a : Element H} (ha : a.actor = 1) (h : x * a = a * x) (y : H) :
    a.base (x.actor⁻¹ * y) = a.base y := by
  have e := congrArg (fun z : Element H => z.base y) h
  simp only [mul_base, ha, inv_one, one_mul] at e
  exact add_left_cancel (e.trans (add_comm _ _))

theorem moves_delta (x : Element H) (hx : x.actor ≠ 1) :
    ∃ a : Element H, a.actor = 1 ∧ cmt x a ≠ 1 := by
  classical
  let a : Element H := ⟨fun y => if y = 1 then 1 else 0, 1⟩
  refine ⟨a, rfl, ?_⟩
  intro h
  have e := fixed (a := a) rfl (commute_of_cmt_one h) 1
  simp [a, hx] at e

/-- Put the actors in the first factor and extend functions by zero off H × {1}. -/
noncomputable def extend (H K : Type) [Group H] [Group K] :
    Element H →* Element (H × K) := by
  classical
  refine
    { toFun := fun a => ⟨fun y => if y.2 = 1 then a.base y.1 else 0, (a.actor, 1)⟩
      map_one' := ?_
      map_mul' := ?_ }
  · apply Element.ext
    · funext y
      simp
    · rfl
  · intro a b
    apply Element.ext
    · funext y
      by_cases hy : y.2 = 1 <;> simp [hy]
    · simp

theorem disjoint_slice (a : Element H) (ha : a.actor = 1) (hne : a ≠ 1)
    (x : Element (H × K)) (hx : x.actor.2 ≠ 1) :
    cmt (extend H K a) x ≠ 1 := by
  classical
  intro h
  have he : (extend H K a).actor = 1 := by simp [extend, ha]
  apply hne
  apply Element.ext
  · funext y
    have e := fixed he (commute_of_cmt_one h).symm (y, 1)
    simpa [extend, hx] using e.symm
  · exact ha

end WreathModel

open WreathModel in
def wreath (H : Type) [Group H] : Wreath H where
  G := Element H
  p := project H
  onto := fun h => ⟨⟨fun _ => 0, h⟩, rfl⟩
  comm := ker_comm
  cube := ker_cube
  shift := moves_delta

theorem makeWreath (H : Type) [Group H] : Nonempty (Wreath H) := ⟨wreath H⟩

theorem extendWreath {H K : Type} [Group H] [Group K] :
    ∃ f : (wreath H).G →* (wreath (H × K)).G, ∀ a, (wreath H).p a = 1 → a ≠ 1 →
      ∀ x : (wreath (H × K)).G, ((wreath (H × K)).p x).2 ≠ 1 → cmt (f a) x ≠ 1 :=
  ⟨WreathModel.extend H K, WreathModel.disjoint_slice⟩

end K544
