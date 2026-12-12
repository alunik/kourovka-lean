import K1252.Perm

/-! Right actions of words in an ordinary free group. -/
set_option autoImplicit false
noncomputable section
namespace K1252
variable {ι D : Type} [LinearOrder D]

def walk (X : ι → Perm D) (p : D) (w : FreeGroup ι) : D :=
  act p (FreeGroup.lift X w)

def Regular (X : ι → Perm D) : Prop := ∀ p, Function.Bijective (walk X p)

@[simp] theorem walk_one (X : ι → Perm D) (p : D) : walk X p 1 = p := by
  simp [walk]

@[simp] theorem walk_of (X : ι → Perm D) (p : D) (i : ι) :
    walk X p (FreeGroup.of i) = act p (X i) := by simp [walk]

theorem walk_mul (X : ι → Perm D) (p : D) (u v : FreeGroup ι) :
    walk X p (u * v) = walk X (walk X p u) v := by simp [walk]

theorem walk_le (X : ι → Perm D) (p q : D) (u : FreeGroup ι) :
    walk X p u ≤ walk X q u ↔ p ≤ q := act_le

theorem walk_sign (X : ι → Perm D) (p : D) (u v : FreeGroup ι) :
    walk X p u ≤ walk X p v ↔ walk X p (u * v⁻¹) ≤ p := by
  rw [← walk_le X (walk X p u) (walk X p v) v⁻¹, ← walk_mul, ← walk_mul,
    mul_inv_cancel, walk_one]

end K1252
