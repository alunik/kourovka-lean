import K1252.Walk

/-! Term evaluation selects a word by finitely many comparisons. -/
set_option autoImplicit false
noncomputable section
namespace K1252
open Set
variable {ι D E : Type} [LinearOrder D] [LinearOrder E]

inductive Form (ι : Type) where
  | leaf : FreeGroup ι → Form ι
  | sup : Form ι → Form ι → Form ι
  | inf : Form ι → Form ι → Form ι

namespace Form

def eval (X : ι → Perm D) : Form ι → Perm D
  | .leaf w => FreeGroup.lift X w
  | .sup a b => eval X a ⊔ eval X b
  | .inf a b => eval X a ⊓ eval X b

def rev : Form ι → Form ι
  | .leaf w => .leaf w⁻¹
  | .sup a b => .inf a.rev b.rev
  | .inf a b => .sup a.rev b.rev

def pre (u : FreeGroup ι) : Form ι → Form ι
  | .leaf w => .leaf (u * w)
  | .sup a b => .sup (pre u a) (pre u b)
  | .inf a b => .inf (pre u a) (pre u b)

def prod (b : Form ι) : Form ι → Form ι
  | .leaf w => pre w b
  | .sup a c => .sup (prod b a) (prod b c)
  | .inf a c => .inf (prod b a) (prod b c)

theorem eval_pre (X : ι → Perm D) (u : FreeGroup ι) (a : Form ι) :
    (pre u a).eval X = FreeGroup.lift X u * a.eval X := by
  induction a <;> simp_all only [pre, eval, map_mul, mul_sup, mul_inf]

theorem eval_prod (X : ι → Perm D) (b a : Form ι) :
    (prod b a).eval X = a.eval X * b.eval X := by
  induction a <;> simp_all only [prod, eval, eval_pre, sup_mul, inf_mul]

theorem eval_rev (X : ι → Perm D) (a : Form ι) :
    a.rev.eval X = (a.eval X)⁻¹ := by
  induction a <;> simp_all only [rev, eval, map_inv, inv_sup, inv_inf]

def words : Form ι → Set (FreeGroup ι)
  | .leaf w => {w}
  | .sup a b => words a ∪ words b
  | .inf a b => words a ∪ words b

theorem finite_words (a : Form ι) : a.words.Finite := by
  induction a with
  | leaf u => exact finite_singleton u
  | sup _ _ ha hb | inf _ _ ha hb => exact ha.union hb

theorem choose_same (a : Form ι) (X : ι → Perm D) (p : D) (Y : ι → Perm E) (q : E)
    (h : ∀ u ∈ a.words, ∀ v ∈ a.words, walk X p u ≤ walk X p v ↔ walk Y q u ≤ walk Y q v) :
    ∃ w ∈ a.words, act p (a.eval X) = walk X p w ∧ act q (a.eval Y) = walk Y q w := by
  induction a with
  | leaf w => exact ⟨w, mem_singleton w, rfl, rfl⟩
  | sup a b ha hb =>
    obtain ⟨u, hu, au, au'⟩ := ha fun u i v j => h u (Or.inl i) v (Or.inl j)
    obtain ⟨v, hv, bv, bv'⟩ := hb fun u i v j => h u (Or.inr i) v (Or.inr j)
    simp only [eval, act_sup, au, au', bv, bv']
    rcases le_total (walk X p u) (walk X p v) with k | k
    · exact ⟨v, Or.inr hv, sup_eq_right.mpr k, sup_eq_right.mpr ((h u (Or.inl hu) v (Or.inr hv)).mp k)⟩
    · exact ⟨u, Or.inl hu, sup_eq_left.mpr k, sup_eq_left.mpr ((h v (Or.inr hv) u (Or.inl hu)).mp k)⟩
  | inf a b ha hb =>
    obtain ⟨u, hu, au, au'⟩ := ha fun u i v j => h u (Or.inl i) v (Or.inl j)
    obtain ⟨v, hv, bv, bv'⟩ := hb fun u i v j => h u (Or.inr i) v (Or.inr j)
    simp only [eval, act_inf, au, au', bv, bv']
    rcases le_total (walk X p u) (walk X p v) with k | k
    · exact ⟨u, Or.inl hu, inf_eq_left.mpr k, inf_eq_left.mpr ((h u (Or.inl hu) v (Or.inr hv)).mp k)⟩
    · exact ⟨v, Or.inr hv, inf_eq_right.mpr k, inf_eq_right.mpr ((h v (Or.inr hv) u (Or.inl hu)).mp k)⟩
end Form

def Term.form : Term ι → Form ι
  | .var i => .leaf (FreeGroup.of i)
  | .one => .leaf 1
  | .mul a b => Form.prod b.form a.form
  | .inv a => a.form.rev
  | .sup a b => .sup a.form b.form
  | .inf a b => .inf a.form b.form

theorem Term.eval_form (a : Term ι) (X : ι → Perm D) :
    a.form.eval X = a.eval X := by
  induction a <;> simp_all only [form, Form.eval, Term.eval, Form.eval_prod,
    Form.eval_rev, FreeGroup.lift_apply_of, map_one]

end K1252
