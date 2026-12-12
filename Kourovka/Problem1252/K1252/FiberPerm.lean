import K1252.FiberTerms

/-! A wreath product labelled by increasing automorphisms acts on a
lexicographic product, respecting all four operations and the identity. -/
set_option autoImplicit false
noncomputable section
namespace K1252.Fiber

variable {D B : Type} [LinearOrder D] [LinearOrder B] {ι κ : Type}

theorem pair_le (v u : D) (b c : B) :
    toLex (v,b) ≤ toLex (u,c) ↔ v < u ∨ v = u ∧ b ≤ c := Prod.Lex.toLex_le_toLex

theorem pair_same_le (v : D) {b c : B} (h : b ≤ c) :
    toLex (v,b) ≤ toLex (v,c) := (pair_le _ _ _ _).mpr (Or.inr ⟨rfl,h⟩)

theorem pair_same_sup (v : D) (b c : B) :
    toLex (v,b ⊔ c) = toLex (v,b) ⊔ toLex (v,c) := by
  rcases le_total b c with h | h
  · rw [sup_eq_right.mpr h, sup_eq_right.mpr (pair_same_le v h)]
  · rw [sup_eq_left.mpr h, sup_eq_left.mpr (pair_same_le v h)]

theorem pair_same_inf (v : D) (b c : B) :
    toLex (v,b ⊓ c) = toLex (v,b) ⊓ toLex (v,c) := by
  rcases le_total b c with h | h
  · rw [inf_eq_left.mpr h, inf_eq_left.mpr (pair_same_le v h)]
  · rw [inf_eq_right.mpr h, inf_eq_right.mpr (pair_same_le v h)]

def assemble (g : Wreath D (Perm B)) : Perm (D ×ₗ B) :=
  MulOpposite.op {
    toFun := fun z => toLex (act (ofLex z).1 g.base, act (ofLex z).2 (g.label (ofLex z).1))
    invFun := fun z => toLex (act (ofLex z).1 g.base⁻¹,
      act (ofLex z).2 (g.label (act (ofLex z).1 g.base⁻¹))⁻¹)
    left_inv := by
      rintro ⟨v,b⟩
      change toLex (act (act v g.base) g.base⁻¹,
        act (act b (g.label v)) (g.label (act (act v g.base) g.base⁻¹))⁻¹) = toLex (v,b)
      rw [act_cancel, act_cancel]
    right_inv := by
      rintro ⟨v,b⟩
      change toLex (act (act v g.base⁻¹) g.base,
        act (act b (g.label (act v g.base⁻¹))⁻¹) (g.label (act v g.base⁻¹))) = toLex (v,b)
      rw [act_cancel', act_cancel']
    map_rel_iff' := by
      rintro ⟨v,b⟩ ⟨u,c⟩
      change toLex (act v g.base, act b (g.label v)) ≤ toLex (act u g.base, act c (g.label u)) ↔
        toLex (v,b) ≤ toLex (u,c)
      rw [pair_le, pair_le, act_lt]
      by_cases e : v = u
      · subst u; simp
      · have ne : act v g.base ≠ act u g.base := fun h => e (g.base.unop.injective h)
        simp [e,ne] }

@[simp] theorem act_assemble (g : Wreath D (Perm B)) (v : D) (b : B) :
    act (toLex (v,b)) (assemble g) = toLex (act v g.base, act b (g.label v)) := rfl

theorem assemble_injective [Nonempty B] :
    Function.Injective (assemble (D := D) (B := B)) := by
  intro g h eq
  have he (v : D) (b : B) := congrArg (act (toLex (v,b))) eq
  apply Wreath.ext
  · obtain ⟨b⟩ := ‹Nonempty B›
    exact perm_ext fun v => congrArg (fun z => (ofLex z).1) (he v b)
  · exact funext fun v => perm_ext fun b => congrArg (fun z => (ofLex z).2) (he v b)

@[simp] theorem assemble_one : assemble (1 : Wreath D (Perm B)) = 1 := by
  apply perm_ext; rintro ⟨v,b⟩; rfl

@[simp] theorem assemble_mul (g h : Wreath D (Perm B)) :
    assemble (g * h) = assemble g * assemble h := by
  apply perm_ext; rintro ⟨v,b⟩; rfl

def assembleHom : Wreath D (Perm B) →* Perm (D ×ₗ B) where
  toFun := assemble
  map_mul' := assemble_mul
  map_one' := assemble_one

@[simp] theorem assemble_inv (g : Wreath D (Perm B)) : assemble g⁻¹ = (assemble g)⁻¹ :=
  map_inv assembleHom g

@[simp] theorem assemble_sup (g h : Wreath D (Perm B)) :
    assemble (g ⊔ h) = assemble g ⊔ assemble h := by
  apply perm_ext
  rintro ⟨v,b⟩
  change act (toLex (v,b)) (assemble (Wreath.join g h)) = act (toLex (v,b)) (assemble g ⊔ assemble h)
  rw [act_sup, act_assemble, act_assemble, act_assemble]
  simp only [Wreath.join, act_sup]
  rcases lt_trichotomy (act v g.base) (act v h.base) with a | a | a
  · rw [if_pos a, sup_eq_right.mpr a.le, sup_eq_right.mpr ((pair_le _ _ _ _).mpr (Or.inl a))]
  · simp only [a, lt_self_iff_false, if_false, sup_idem, act_sup, pair_same_sup]
  · rw [if_neg a.not_gt, if_pos a, sup_eq_left.mpr a.le,
      sup_eq_left.mpr ((pair_le _ _ _ _).mpr (Or.inl a))]

@[simp] theorem assemble_inf (g h : Wreath D (Perm B)) :
    assemble (g ⊓ h) = assemble g ⊓ assemble h := by
  apply perm_ext
  rintro ⟨v,b⟩
  change act (toLex (v,b)) (assemble (Wreath.meet g h)) = act (toLex (v,b)) (assemble g ⊓ assemble h)
  rw [act_inf, act_assemble, act_assemble, act_assemble]
  simp only [Wreath.meet, act_inf]
  rcases lt_trichotomy (act v g.base) (act v h.base) with a | a | a
  · rw [if_pos a, inf_eq_left.mpr a.le, inf_eq_left.mpr ((pair_le _ _ _ _).mpr (Or.inl a))]
  · simp only [a, lt_self_iff_false, if_false, inf_idem, act_inf, pair_same_inf]
  · rw [if_neg a.not_gt, if_pos a, inf_eq_right.mpr a.le,
      inf_eq_right.mpr ((pair_le _ _ _ _).mpr (Or.inl a))]

def block (X : ι → Perm D) (a : D × ι → Perm B) : ι → Perm (D ×ₗ B) :=
  fun i => assemble (lift X a i)

@[simp] theorem act_block (X : ι → Perm D) (a : D × ι → Perm B) (v : D) (b : B) (i : ι) :
    act (toLex (v,b)) (block X a i) = toLex (act v (X i), act b (a (v,i))) := rfl

theorem block_injective [Nonempty B] (X : ι → Perm D) :
    Function.Injective (block (B := B) X) := by
  intro a b h
  exact lift_injective X (funext fun i => assemble_injective (congrFun h i))

theorem eval_block (X : ι → Perm D) (a : D × ι → Perm B) (t : Term ι) :
    t.eval (block X a) = assemble (t.eval (lift X a)) := by
  induction t <;> simp_all only [Term.eval, assemble_one, assemble_mul, assemble_inv, assemble_sup,
    assemble_inf]; rfl

theorem run_block (T : κ → Term ι) (X : ι → Perm D) (a : D × ι → Perm B) :
    run T (block X a) = block (run T X) (run (deriv X T) a) := by
  funext i
  exact (eval_block X a (T i)).trans (congrArg assemble (congrFun (run_lift T X a) i))

end K1252.Fiber
