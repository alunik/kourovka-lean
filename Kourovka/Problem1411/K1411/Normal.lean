import K1411.Height

noncomputable section
namespace K1411

/-- Reduced alternating words, with the sum of their upper-triangular increments.
The prefix just before each nonconstant upper step must be ready for degree growth. -/
inductive Normal (f : P → V) : P → V → Prop where
  | base {c : P} (hc : c ∈ consts) : Normal f c 0
  | step {g b c : P} {w : V} (prev : Normal f g w) (hr : Ready g)
      (hb : b ∈ borel) (hn : b ∉ consts) (hc : c ∈ consts) :
      Normal f (g * b * c) (w + (f (g*b) - f g))

variable {f : P → V} {g b c : P} {w : V}

theorem Normal.unique_at_one (h : Normal f g w) (he : g = 1) : w = 0 := by
  cases h with
  | base _ => rfl
  | @step a d e z _ hr hd hn hc =>
    exfalso
    apply raised_not_const (raised_mul hr hd hn)
    have hm := consts.mul_mem (show a*d*e ∈ consts by rw [he]; exact consts.one_mem)
        (consts.inv_mem hc)
    simpa only [mul_inv_cancel_right] using hm

theorem Normal.appendC (h : Normal f g w) (hc : c ∈ consts) : Normal f (g*c) w := by
  cases h with
  | base ha => exact .base (consts.mul_mem ha hc)
  | step h hr hb hn hd =>
    rw [mul_assoc]
    exact .step h hr hb hn (consts.mul_mem hd hc)

variable (fr : ∀ g t : P, t ∈ consts → t ∈ borel → f (g*t) = f g)
include fr

lemma Normal.appendReady (h : Normal f g w) (hr : Ready g) (hb : b ∈ borel) :
    Normal f (g*b) (w + (f (g*b) - f g)) := by
  by_cases hc : b ∈ consts
  · rw [fr g b hc hb, sub_self, add_zero]
    exact h.appendC hc
  · simpa only [mul_one] using h.step hr hb hc consts.one_mem

lemma Normal.appendB (h : Normal f g w) (hb : b ∈ borel) :
    Normal f (g*b) (w + (f (g*b) - f g)) := by
  by_cases hg : Ready g
  · exact h.appendReady fr hg hb
  cases h with
  | base hc => exact (hg (ready_const hc)).elim
  | @step a d e z h hr hd hn hc =>
    have he : e ∈ borel := by
      by_contra he
      exact hg (ready_mul (raised_mul hr hd hn) hc he)
    have ht := h.appendReady fr hr (borel.mul_mem (borel.mul_mem hd he) hb)
    rw [← mul_assoc a (d*e) b, ← mul_assoc a d e] at ht
    rw [fr (a*d) e hc he]
    convert ht using 1
    abel

lemma Normal.iffB (g b : P) (w : V) (hb : b ∈ borel) :
    Normal f g w ↔ Normal f (g*b) (w + (f (g*b) - f g)) := by
  refine ⟨fun h => h.appendB fr hb, fun h => ?_⟩
  have ht := h.appendB fr (borel.inv_mem hb)
  rw [mul_inv_cancel_right, add_assoc, sub_add_sub_cancel, sub_self, add_zero] at ht
  exact ht

omit fr in
lemma Normal.iffC (g c : P) (w : V) (hc : c ∈ consts) :
    Normal f g w ↔ Normal f (g*c) w := by
  refine ⟨fun h => h.appendC hc, fun h => ?_⟩
  simpa only [mul_inv_cancel_right] using h.appendC (consts.inv_mem hc)

end K1411
