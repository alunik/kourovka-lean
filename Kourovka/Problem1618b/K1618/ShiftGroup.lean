import Mathlib

/-! The ordered extension by the shift. -/

noncomputable section
namespace K1618.Shift
open SemidirectProduct Multiplicative

variable {W : Type} [Group W]

/-- The shift action of the infinite cyclic group. -/
def action (δ : MulAut W) : Multiplicative ℤ →* MulAut W where
  toFun i := δ ^ i.toAdd
  map_one' := by simp
  map_mul' i j := by rw [toAdd_mul, zpow_add]

abbrev Ambient (δ : MulAut W) := SemidirectProduct W (Multiplicative ℤ) (action δ)

def t (δ : MulAut W) : Ambient δ := inr (ofAdd 1)

theorem t_conj (δ : MulAut W) (w : W) :
    t δ * inl w * (t δ)⁻¹ = inl (δ w) := by
  unfold t
  rw [← map_inv, ← inl_aut]
  change inl ((δ ^ (1 : ℤ)) w) = _
  rw [zpow_one]

theorem t_pow_conj (δ : MulAut W) (w : W) (i : ℕ) :
    t δ ^ i * inl w * (t δ ^ i)⁻¹ = inl ((δ ^ i) w) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ' (t δ), pow_succ' δ, MulAut.mul_apply, ← t_conj, ← ih]
    group

section Order

variable [LinearOrder W] {δ : MulAut W}

theorem action_mono (hδ : Monotone δ) (i : Multiplicative ℤ) : Monotone (action δ i) := by
  change Monotone (δ ^ i.toAdd : MulAut W)
  have hi : Monotone (δ⁻¹ : MulAut W) := by
    intro a b h
    apply (hδ.strictMono_of_injective δ.injective).le_iff_le.mp
    simpa only [MulAut.apply_inv_self]
  induction i.toAdd using Int.induction_on with
  | zero => rw [zpow_zero]; exact monotone_id
  | succ i ih =>
    rw [zpow_add_one]
    exact ih.comp hδ
  | pred i ih =>
    rw [zpow_sub, zpow_one]
    exact ih.comp hi

/-- The cyclic quotient is compared first. -/
@[instance_reducible] def lexOrder (δ : MulAut W) : LinearOrder (Ambient δ) :=
  LinearOrder.lift' (fun g => toLex (g.right.toAdd, g.left)) (by
    intro x y h
    have he := toLex.injective h
    exact SemidirectProduct.ext (congrArg Prod.snd he) (toAdd.injective (congrArg Prod.fst he)))

theorem lex_le_iff (a b : Ambient δ) :
    letI := lexOrder δ
    a ≤ b ↔ a.right.toAdd < b.right.toAdd ∨ a.right = b.right ∧ a.left ≤ b.left := by
  change toLex (a.right.toAdd, a.left) ≤ toLex (b.right.toAdd, b.left) ↔ _
  rw [Prod.Lex.toLex_le_toLex]
  simp only [EmbeddingLike.apply_eq_iff_eq]

theorem lex_left [MulLeftMono W] (hδ : Monotone δ) :
    letI := lexOrder δ
    MulLeftMono (Ambient δ) := by
  let _ := lexOrder δ
  constructor
  intro x a b h
  rw [lex_le_iff] at h ⊢
  rw [mul_right, mul_right, toAdd_mul, toAdd_mul, mul_left, mul_left]
  rcases h with h | ⟨he, h⟩
  · exact .inl (add_lt_add_right h _)
  · exact .inr ⟨congrArg (x.right * ·) he, mul_le_mul_right (action_mono hδ _ h) _⟩

theorem lex_right [MulRightMono W] (δ : MulAut W) :
    letI := lexOrder δ
    MulRightMono (Ambient δ) := by
  let _ := lexOrder δ
  constructor
  intro x a b h
  change a * x ≤ b * x
  rw [lex_le_iff] at h ⊢
  rw [mul_right, mul_right, toAdd_mul, toAdd_mul, mul_left, mul_left]
  rcases h with h | ⟨he, h⟩
  · exact .inl (add_lt_add_left h _)
  · rw [he]
    exact .inr ⟨rfl, mul_le_mul_left h _⟩

end Order
end K1618.Shift
