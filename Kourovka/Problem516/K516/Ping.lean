import K516.Coproduct

/-!
A family of representations of a free product depending on one complex parameter.
A rank-one transvection between successive syllables increases a distinguished
polynomial degree. For a countable group a single parameter separates every word.
-/

noncomputable section
namespace K516.Ping

open Polynomial
variable {E : Type} [AddCommGroup E] [Module ℂ E]

/-- The scalar evaluations of a vector polynomial have degree at most n,
and the distinguished one has degree exactly n with nonzero top coefficient. -/
private def Leading (b : E →ₗ[ℂ] ℂ) (v : ℂ → E) : Prop :=
  ∃ n : ℕ, ∀ d : E →ₗ[ℂ] ℂ, ∃ p : ℂ[X], (∀ t, p.eval t = d (v t)) ∧
    p.natDegree ≤ n ∧ (d = b → p.coeff n ≠ 0)

private theorem leading_const {b : E →ₗ[ℂ] ℂ} {v : E} (h : b v ≠ 0) :
    Leading b (fun _ => v) := by
  refine ⟨0, fun d => ⟨C (d v), fun t => eval_C, by simp, ?_⟩⟩
  rintro rfl
  simpa

private theorem Leading.finite {b : E →ₗ[ℂ] ℂ} {v : ℂ → E} (h : Leading b v) :
    {t | b (v t) = 0}.Finite := by
  obtain ⟨n, h⟩ := h
  obtain ⟨p, hp, -, hc⟩ := h b
  have hn : p ≠ 0 := fun hz => hc rfl (by simp [hz])
  apply (finite_setOfPred_isRoot hn).subset
  intro t ht
  exact (hp t).trans ht

private def shear (a : E) (b : E →ₗ[ℂ] ℂ) (t : ℂ) : Module.End ℂ E :=
  1 + t • b.smulRight a

private theorem shear_apply (a : E) (b : E →ₗ[ℂ] ℂ) (t : ℂ) (z : E) :
    shear a b t z = z + t • b z • a := rfl

private theorem shear_fix {a : E} {b : E →ₗ[ℂ] ℂ} (h : b a = 0) (t : ℂ) :
    shear a b t a = a := by simp [shear_apply, h]

private theorem shear_cancel {a : E} {b : E →ₗ[ℂ] ℂ} (h : b a = 0) (t : ℂ) :
    shear a b t * shear a b (-t) = 1 := by
  ext z
  simp [Module.End.mul_apply, shear_apply, h]

private theorem Leading.step {b : E →ₗ[ℂ] ℂ} {a : E} {v : ℂ → E} (h : Leading b v)
    (f : Module.End ℂ E) (hf : b (f a) ≠ 0) (s : ℂ) (hs : s ≠ 0) :
    Leading b (fun t => f (shear a b (s * t) (v t))) := by
  obtain ⟨n, h⟩ := h
  obtain ⟨p, hp, hdeg, hc⟩ := h b
  refine ⟨n + 1, fun d => ?_⟩
  obtain ⟨q, hq, hqd, -⟩ := h (d.comp f)
  refine ⟨q + C (s * d (f a)) * (X * p), ?_, ?_, ?_⟩
  · intro t
    simp [hp, hq, shear_apply, smul_eq_mul]
    ring
  · apply (natDegree_add_le _ _).trans
    refine max_le (hqd.trans (Nat.le_succ _)) ((natDegree_C_mul_le _ _).trans ?_)
    exact natDegree_mul_le.trans (by rw [natDegree_X, add_comm]; exact Nat.add_le_add_right hdeg 1)
  · rintro rfl
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hqd), zero_add,
        coeff_C_mul, coeff_X_mul]
    exact mul_ne_zero (mul_ne_zero hs hf) (hc rfl)


variable {L R : Type} [Group L] [Group R]
  (f : L →* Module.End ℂ E) (g : R →* Module.End ℂ E)
  {a : E} {b : E →ₗ[ℂ] ℂ} (h : b a = 0)

private def conjugate (t : ℂ) : R →* Module.End ℂ E where
  toFun x := shear a b t * g x * shear a b (-t)
  map_one' := by rw [map_one, mul_one, shear_cancel h]
  map_mul' x y := by
    have cancel : shear a b (-t) * shear a b t = 1 := by
      simpa only [neg_neg] using shear_cancel h (-t)
    rw [map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (shear a b (-t)) (shear a b t), cancel, one_mul]

private def family (t : ℂ) : CP L R →* Module.End ℂ E :=
  Monoid.Coprod.lift f (conjugate g h t)

private theorem family_left (l : L) (t : ℂ) (z : E) :
    family f g h t (CP.left L R l) z = f l z := rfl

private theorem family_right (x : R) (t : ℂ) (z : E) :
    shear a b (-t) (family f g h t (CP.right L R x) z) =
      g x (shear a b (-t) z) := by
  have cancel : shear a b (-t) * shear a b t = 1 := by
    simpa only [neg_neg] using shear_cancel h (-t)
  change (shear a b (-t) * shear a b t) (g x (shear a b (-t) z)) = _
  rw [cancel, Module.End.one_apply]

private theorem leading_word (hf : ∀ l : L, l ≠ 1 → b (f l a) ≠ 0)
    (hg : ∀ x : R, x ≠ 1 → b (g x a) ≠ 0) (w : CP L R) :
    w = 1 ∨ Leading b (fun t => family f g h t w a) ∨
      Leading b (fun t => shear a b (-t) (family f g h t w a)) := by
  refine CP.reduced_induction (P := fun w => Leading b (fun t => family f g h t w a))
    (Q := fun w => Leading b (fun t => shear a b (-t) (family f g h t w a))) ?_ ?_ ?_ ?_ w
  · intro l hl
    exact leading_const (hf l hl)
  · intro x hx
    simp only [family_right, shear_fix h]
    exact leading_const (hg x hx)
  · intro l v hl hv
    have ih := hv.step (f l) (hf l hl) 1 one_ne_zero
    simp only [one_mul, ← Module.End.mul_apply (shear a b _) (shear a b _),
      shear_cancel h, Module.End.one_apply] at ih
    simp only [map_mul, Module.End.mul_apply, family_left]
    exact ih
  · intro x v hx hv
    have ih := hv.step (g x) (hg x hx) (-1) (neg_ne_zero.mpr one_ne_zero)
    simp only [map_mul, Module.End.mul_apply, family_right]
    simpa only [neg_one_mul] using ih

include h in
/-- A common separating rank-one coefficient suffices to represent a countable free product. -/
theorem exists_embedding [Countable L] [Countable R]
    (hf : ∀ l : L, l ≠ 1 → b (f l a) ≠ 0)
    (hg : ∀ x : R, x ≠ 1 → b (g x a) ≠ 0) :
    ∃ k : CP L R →* Module.End ℂ E, Function.Injective k := by
  let B (w : {w : CP L R // w ≠ 1}) := {t : ℂ | family f g h t w.val = 1}
  have fin (w : {w : CP L R // w ≠ 1}) : (B w).Finite := by
    rcases leading_word f g h hf hg w.val with hw | hw | hw
    · exact (w.property hw).elim
    · apply hw.finite.subset
      intro t ht
      change family f g h t w.val = 1 at ht
      simpa only [Set.mem_ofPred_eq, ht, Module.End.one_apply] using h
    · apply hw.finite.subset
      intro t ht
      change family f g h t w.val = 1 at ht
      simpa only [Set.mem_ofPred_eq, ht, Module.End.one_apply, shear_fix h] using h
  have cnt : (⋃ w, B w).Countable := Set.countable_iUnion (fun w => (fin w).countable)
  obtain ⟨t, ht⟩ := (cnt.dense_compl ℂ).nonempty
  refine ⟨family f g h t, (injective_iff_map_eq_one _).mpr ?_⟩
  intro w hw
  by_contra hn
  exact ht (Set.mem_iUnion.mpr ⟨⟨w, hn⟩, hw⟩)

end K516.Ping

