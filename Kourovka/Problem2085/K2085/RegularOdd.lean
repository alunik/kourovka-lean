import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Parity

set_option autoImplicit false
noncomputable section
namespace K2085.Regular

open FreeGroup

variable {α G : Type}

private abbrev Ltr (α : Type) := α × Bool
private abbrev Raw (α : Type) := List (Ltr α)

/-- The regular wreath extension of a finite quotient by independent order-three
coordinates on its signed edge germs. -/
private structure Lamp (α G : Type) where
  base : G
  light : G → Ltr α → ZMod 3

namespace Lamp

private def equiv : Lamp α G ≃ G × (G → Ltr α → ZMod 3) :=
  ⟨fun d => (d.base, d.light), fun d => ⟨d.1, d.2⟩, fun _ => rfl, fun _ => rfl⟩

private noncomputable instance instFintype [Fintype α] [Fintype G] : Fintype (Lamp α G) := by
  classical
  exact Fintype.ofEquiv _ equiv.symm

private theorem odd [Fintype α] [Fintype G] (h : Odd (Fintype.card G)) :
    Odd (Fintype.card (Lamp α G)) := by
  classical
  rw [Fintype.card_congr equiv, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, ZMod.card]
  exact h.mul ((show Odd 3 from ⟨1, rfl⟩).pow.pow)

private theorem ext {a b : Lamp α G} (hb : a.base = b.base)
    (hl : ∀ g x, a.light g x = b.light g x) : a = b := by
  exact equiv.injective (Prod.ext hb (funext fun g => funext (hl g)))

variable [Group G]

private instance instGroup : Group (Lamp α G) where
  one := ⟨1, fun _ _ => 0⟩
  mul d e := ⟨d.base * e.base, fun g x => d.light g x + e.light (d.base⁻¹ * g) x⟩
  inv d := ⟨d.base⁻¹, fun g x => -d.light (d.base * g) x⟩
  one_mul d := by
    apply ext (one_mul _)
    intro g x
    change 0 + d.light ((1 : G)⁻¹ * g) x = _
    simp
  mul_one d := by
    apply ext (mul_one _)
    intro g x
    exact add_zero _
  mul_assoc a b c := by
    apply ext (mul_assoc _ _ _)
    intro g x
    change a.light g x + b.light (a.base⁻¹ * g) x +
        c.light ((a.base * b.base)⁻¹ * g) x =
      a.light g x + (b.light (a.base⁻¹ * g) x + c.light (b.base⁻¹ * (a.base⁻¹ * g)) x)
    simp only [mul_inv_rev, mul_assoc, add_assoc]
  inv_mul_cancel d := by
    apply ext (inv_mul_cancel _)
    intro g x
    change -d.light (d.base * g) x + d.light (d.base⁻¹⁻¹ * g) x = 0
    simp

open scoped Classical

private def flip (x : Ltr α) : Ltr α := (x.1, !x.2)

private def step (p : G) (x : Ltr α) : Lamp α G :=
  ⟨p, fun g y => (if g = p ∧ y = x then 1 else 0) -
    (if g = 1 ∧ y = flip x then 1 else 0)⟩

private theorem step_inv (p : G) (x : Ltr α) :
    (step p x)⁻¹ = step p⁻¹ (flip x) := by
  refine ext ?_ ?_
  · rfl
  intro g y
  change -(step p x).light (p * g) y = _
  simp only [step, flip, Bool.not_not, neg_sub, mul_eq_left, mul_eq_one_iff_inv_eq]
  simp [eq_comm]
  by_cases h : g = p⁻¹ ∧ y = (x.1, !x.2) <;> simp only [h, ↓reduceIte]

variable (f : FreeGroup α →* G)

private def liftF : FreeGroup α →* Lamp α G :=
  FreeGroup.lift fun a => step (f (FreeGroup.of a)) (a, true)

private theorem lift_single (x : Ltr α) :
    liftF f (FreeGroup.mk [x]) = step (f (FreeGroup.mk [x])) x := by
  rcases x with ⟨a, _ | _⟩
  · change liftF f (FreeGroup.of a)⁻¹ = step (f (FreeGroup.of a)⁻¹) _
    rw [_root_.map_inv, _root_.map_inv, liftF, FreeGroup.lift_apply_of, step_inv]
    rfl
  · change liftF f (FreeGroup.of a) = _
    rw [liftF, FreeGroup.lift_apply_of]
    rfl

private theorem light_cons (x : Ltr α) (v : Raw α) (g : G) (y : Ltr α) :
    (liftF f (FreeGroup.mk (x :: v))).light g y =
      (step (f (FreeGroup.mk [x])) x).light g y +
      (liftF f (FreeGroup.mk v)).light ((f (FreeGroup.mk [x]))⁻¹ * g) y := by
  change (liftF f (FreeGroup.mk ([x] ++ v))).light g y = _
  rw [← mul_mk, _root_.map_mul, lift_single]
  rfl

private theorem light_zero (v : Raw α) (g : G) (y : Ltr α)
    (hfirst : g = 1 → ∀ a t, v = a :: t → y ≠ flip a)
    (hpre : ∀ s t, v = s ++ t → s ≠ [] → f (FreeGroup.mk s) ≠ g) :
    (liftF f (FreeGroup.mk v)).light g y = 0 := by
  induction v generalizing g with
  | nil => rw [← one_eq_mk, _root_.map_one]; rfl
  | cons a v ih =>
    have ha : f (FreeGroup.mk [a]) ≠ g := hpre [a] v rfl (by simp)
    have hb : ¬(g = 1 ∧ y = flip a) := fun h => hfirst h.1 a v rfl h.2
    have hne : (f (FreeGroup.mk [a]))⁻¹ * g ≠ 1 := by
      intro h
      exact ha (inv_mul_eq_one.mp h)
    have hp : ∀ s t, v = s ++ t → s ≠ [] → f (FreeGroup.mk s) ≠ (f (FreeGroup.mk [a]))⁻¹ * g := by
      intro s t he _ hs
      apply hpre ([a] ++ s) t (by simp [he]) (by simp)
      rw [← mul_mk, _root_.map_mul, hs, mul_inv_cancel_left]
    rw [light_cons, ih _ (fun h => (hne h).elim) hp]
    simp only [step, ha.symm, false_and, ↓reduceIte, hb, sub_zero, add_zero]

private theorem separates_succ {n : ℕ}
    (h : ∀ v : Raw α, IsReduced v → v ≠ [] → v.length ≤ n → f (FreeGroup.mk v) ≠ 1)
    (v : Raw α) (hv : IsReduced v) (hne : v ≠ []) (hlen : v.length ≤ n+1) :
    liftF f (FreeGroup.mk v) ≠ 1 := by
  cases v with
  | nil => contradiction
  | cons a v =>
    have hz : (liftF f (FreeGroup.mk v)).light 1 a = 0 := by
      apply light_zero
      · rintro _ b t rfl
        intro e
        have hc := (FreeGroup.isReduced_cons_cons.mp hv).1
        rw [e] at hc
        obtain ⟨_,_ | _⟩ := b <;> simp [flip] at hc
      · intro s t he hn
        apply h s (hv.infix ⟨[a], t, by simp [he]⟩) hn
        simp only [List.length_cons] at hlen
        rw [he, List.length_append] at hlen
        omega
    have hflip : a ≠ flip a := by
      rcases a with ⟨a,_ | _⟩ <;> simp [flip]
    intro he
    have hh : (liftF f (FreeGroup.mk (a :: v))).light (f (FreeGroup.mk [a])) a = 0 := by rw [he]; rfl
    rw [light_cons, inv_mul_cancel, hz] at hh
    simp [step, hflip] at hh

end Lamp

/-- Simultaneous separation of all short nontrivial reduced words by an odd group. -/
theorem odd_short [Fintype α] (n : ℕ) :
    ∃ G : Type, ∃ _ : Group G, ∃ _ : Fintype G, Odd (Fintype.card G) ∧
    ∃ f : FreeGroup α →* G, ∀ v : List (α × Bool), IsReduced v → v ≠ [] →
      v.length ≤ n → f (FreeGroup.mk v) ≠ 1 := by
  induction n with
  | zero =>
    refine ⟨PUnit, inferInstance, inferInstance, by simp, 1, ?_⟩
    intro v _ hn hv
    exact (hn (List.eq_nil_of_length_eq_zero (by omega))).elim
  | succ n ih =>
    obtain ⟨G, gG, ftG, hG, f, hf⟩ := ih
    exact ⟨Lamp α G, inferInstance, inferInstance, Lamp.odd hG, Lamp.liftF f,
      Lamp.separates_succ f hf⟩

end K2085.Regular
