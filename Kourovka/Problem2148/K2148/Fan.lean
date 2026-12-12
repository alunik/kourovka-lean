import K2148.Correction

/-!
# Exact preservation of the polygon product

Use a fan from the original vertex 1.  Lift the radial sides by literal
prefix products in the extension.  The first and last triangles may be
degenerate in the base.  This convention gives one triangle per side.
The initial and final radial sides have no corrections.
-/
namespace K2148.Correction

open List

/-- A side with its original starting vertex and extension label. -/
structure Side (Q G C : Type*) where
  start : G
  marks : List (C × ℤ)
  label : Q

variable {Q G C : Type*} [Group Q] [Group G] {p : Q →* G} {f : C → Q}

section Sides
variable [MulAction G C]

/-- The new extension label of an oriented side. -/
def Side.updated (f : C → Q) (s : Side Q G C) : Q :=
  step f s.start s.marks s.label

/-- The inverse side after an arbitrary translation in the base. -/
def Side.mate (p : Q →* G) (t : G) (s : Side Q G C) : Side Q G C :=
  ⟨t * (s.start * p s.label), translate t (backwards s.marks), s.label⁻¹⟩

theorem Side.updated_mate (hf : Equivariant p f) (t : G) (s : Side Q G C) :
    (s.mate p t).updated f = (s.updated f)⁻¹ :=
  step_reverse_translate hf rfl t s.marks

theorem Side.updated_power (f : C → Q) (a : G) (x : C) (i k : ℤ) :
    Side.updated f ⟨a, [(a • x,i)], f x ^ k⟩ = f x ^ (k+i) :=
  step_power f a x i k

end Sides

variable [DecidableEq C] {d : G → G → ℕ} {δ : G → C → ℕ}

/-- A sequence of balanced triangles. At the next side the radial
label is multiplied by the original side label, and the new radial
marks are inherited from the opposite orientation in the triangle. -/
inductive Fan (p : Q →* G) (d : G → G → ℕ) (δ : G → C → ℕ) :
    Q → List (C × ℤ) → List (Side Q G C) → Prop where
  | nil (z : Q) : Fan p d δ z [] []
  | cons {z : Q} {r t : List (C × ℤ)} {x : Side Q G C} {w : List (Side Q G C)}
      (he : x.start = p z)
      (hab : OrderedSide d δ 1 x.start (r.map Prod.fst))
      (hbc : OrderedSide d δ x.start (p (z * x.label)) (x.marks.map Prod.fst))
      (hca : OrderedSide d δ (p (z * x.label)) 1 ((backwards t).map Prod.fst))
      (hb : ∀ v, total (r ++ x.marks ++ backwards t) v = 0)
      (ht : Fan p d δ (z * x.label) t w) :
      Fan p d δ z r (x :: w)

variable [MulAction G C] {z : Q} {r : List (C × ℤ)} {w : List (Side Q G C)}

/-- Every triangle transports the updated prefix exactly to the next
updated prefix. Multiplication telescopes without commuting any terms. -/
theorem Fan.product (hf : Equivariant p f) (h : Fan p d δ z r w) :
    step f (1 : G) r z * (w.map (Side.updated f)).prod =
      z * (w.map Side.label).prod := by
  induction h with
  | nil z => simp [step]
  | @cons z r t x w he hab hbc hca hb _ ih =>
    have hp : 1 * p z = x.start := by rw [one_mul, he]
    have hp' : x.start * p x.label = p (z * x.label) := by rw [he, map_mul]
    have ht := triangle_preserved hf hp hp' (z * x.label)⁻¹ hab hbc hca hb
    rw [step_reverse hf (one_mul (p (z * x.label))), mul_inv_cancel,
      mul_inv_eq_one] at ht
    change step f (1 : G) r z * x.updated f = _ at ht
    rw [map_cons, prod_cons, map_cons, prod_cons, ← mul_assoc, ht, ih, mul_assoc]

/-- In particular the product of all updated boundary labels agrees
with the old product in the extension group. -/
theorem Fan.preserved (hf : Equivariant p f) (h : Fan p d δ 1 [] w) :
    (w.map (Side.updated f)).prod = (w.map Side.label).prod := by
  simpa [step] using h.product hf

end K2148.Correction
