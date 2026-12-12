import K2085.QuadraticCount
import Mathlib.Tactic.Group

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085.Quadratic
open FreeGroup hiding map_inv map_mul map_one
variable {α : Type}

theorem append_mk (u v : Word α) : mk (u ++ v) = mk u * mk v := rfl
theorem inverse_mk (u : Word α) : mk (invRev u) = (mk u)⁻¹ := rfl
theorem bar_mk (x : Letter α) : mk [bar x] = (mk [x])⁻¹ := rfl

def put (a : α) (z : FreeGroup α) : FreeGroup α →* FreeGroup α :=
  lift (fun b => if b = a then z else of b)

theorem put_of (a : α) (z : FreeGroup α) : put a z (of a) = z := by
  simp only [put,lift_apply_of,↓reduceIte]

theorem put_other (a : α) (z : FreeGroup α) (b : α) (h : b ≠ a) :
    put a z (of b) = of b := by
  simp only [put,lift_apply_of,h,↓reduceIte]

theorem put_fixed (a : α) (z : FreeGroup α) (w : Word α) (h : cnt w a = 0) :
    put a z (mk w) = mk w := by
  induction w with
  | nil => exact map_one _
  | cons x w ih =>
    rw [cnt_cons] at h
    have hn : x.1 ≠ a := by
      intro he
      rw [ite_eq_left he] at h
      omega
    have hm : put a z (mk [x]) = mk [x] := by
      rcases x with ⟨b,s⟩
      cases s
      · change put a z (of b)⁻¹ = (of b)⁻¹
        rw [map_inv,put_other _ _ _ hn]
      · exact put_other _ _ _ hn
    change put a z (mk [x] * mk w) = mk [x] * mk w
    rw [map_mul,hm,ih (by omega)]

theorem put_left (a : α) (z t : FreeGroup α)
    (h : put a t (put a z (of a)) = of a) : Function.LeftInverse (put a t) (put a z) := by
  have he : (put a t).comp (put a z) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro b
    change put a t (put a z (of b)) = of b
    by_cases hb : b = a
    · subst b; exact h
    rw [put_other a z b hb,put_other a t b hb]
  intro g
  exact DFunLike.congr_fun he g

theorem letter_left (x : Letter α) (e d : FreeGroup α →* FreeGroup α)
    (h : d (e (mk [x])) = mk [x]) : d (e (of x.1)) = of x.1 := by
  rcases x with ⟨a,s⟩
  cases s
  · change d (e (of a)⁻¹) = (of a)⁻¹ at h
    rw [map_inv,map_inv,inv_inj] at h
    exact h
  · exact h

/-- Change one signed generator by multiplication on both sides by
words in the remaining generators. -/
theorem substitute (x : Letter α) (l r : Word α)
    (hl : cnt l x.1 = 0) (hr : cnt r x.1 = 0) :
    ∃ e : FreeGroup α ≃* FreeGroup α,
      e (mk [x]) = mk l * of x.1 * mk r ∧
      ∀ u : Word α, cnt u x.1 = 0 → e (mk u) = mk u := by
  let z := mk l * of x.1 * mk r
  let e := put x.1 (if x.2 then z else z⁻¹)
  let d := put x.1 ((mk l)⁻¹ * mk [x] * (mk r)⁻¹)
  have he : e (mk [x]) = mk l * of x.1 * mk r := by
    change e (mk [x]) = z
    rcases x with ⟨a,s⟩
    cases s
    · change put a z⁻¹ (of a)⁻¹ = z
      rw [map_inv,put_of,inv_inv]
    · exact put_of a z
  have hd : d (of x.1) = (mk l)⁻¹ * mk [x] * (mk r)⁻¹ := put_of _ _
  have ed : Function.LeftInverse d e := by
    apply put_left
    apply letter_left x e d
    rw [he,map_mul,map_mul,put_fixed _ _ l hl,put_fixed _ _ r hr,hd]
    group
  have de : Function.LeftInverse e d := by
    apply put_left
    rw [hd,map_mul,map_mul,map_inv,map_inv,put_fixed _ _ l hl,put_fixed _ _ r hr,he]
    group
  let E : FreeGroup α ≃* FreeGroup α :=
    { toFun := e
      invFun := d
      left_inv := ed
      right_inv := de
      map_mul' := map_mul e }
  exact ⟨E,he,put_fixed _ _⟩

end K2085.Quadratic
