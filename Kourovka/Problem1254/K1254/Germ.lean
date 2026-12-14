import K1254.Term
import Mathlib.Data.Finset.Union

namespace K1254.T

private theorem tilt_lt {a c : ℝ} (h : a < c) (b d : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → a + ε * b < c + ε * d := by
  rcases le_or_gt b d with hbd | hbd
  · exact ⟨1, one_pos, fun _ hε _ =>
      add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left hbd hε.le)⟩
  · have hp := sub_pos.mpr hbd
    refine ⟨(c - a) / (b - d), div_pos (sub_pos.mpr h) hp, ?_⟩
    intro ε _ hε
    have h' := (lt_div_iff₀ hp).mp hε
    rw [mul_sub, sub_lt_iff_lt_add, sub_add_eq_add_sub, lt_sub_iff_add_lt,
      add_comm _ a] at h'
    exact h'

private theorem tilt_pair (a b c d : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ((a + ε * b) ⊔ (c + ε * d)) =
        (a ⊔ c) + ε * (if a < c then d else if c < a then b else b ⊔ d) ∧
      ((a + ε * b) ⊓ (c + ε * d)) =
        (a ⊓ c) + ε * (if a < c then b else if c < a then d else b ⊓ d) := by
  rcases lt_trichotomy a c with h | h | h
  · obtain ⟨δ, hδ, ht⟩ := tilt_lt h b d
    refine ⟨δ, hδ, fun ε hε ht' => ?_⟩
    have f := (ht ε hε ht').le
    simp only [ite_eq_left h, sup_of_le_right h.le, inf_of_le_left h.le, sup_of_le_right f,
      inf_of_le_left f, and_self]
  · subst c
    refine ⟨1, one_pos, fun ε hε _ => ?_⟩
    rcases le_total b d with h | h
    · have f := add_le_add (le_refl a) (mul_le_mul_of_nonneg_left h hε.le)
      simp only [lt_self_iff_false, ite_false, sup_idem, inf_idem, sup_of_le_right h,
        inf_of_le_left h, sup_of_le_right f, inf_of_le_left f, and_self]
    · have f := add_le_add (le_refl a) (mul_le_mul_of_nonneg_left h hε.le)
      simp only [lt_self_iff_false, ite_false, sup_idem, inf_idem, sup_of_le_left h,
        inf_of_le_right h, sup_of_le_left f, inf_of_le_right f, and_self]
  · obtain ⟨δ, hδ, ht⟩ := tilt_lt h d b
    refine ⟨δ, hδ, fun ε hε ht' => ?_⟩
    have f := (ht ε hε ht').le
    simp only [ite_eq_right (not_lt_of_ge h.le), ite_eq_left h, sup_of_le_left h.le,
      inf_of_le_right h.le, sup_of_le_left f, inf_of_le_right f, and_self]

variable {I : Type}

/-- At a fixed observation point, a term only queries finitely many fibre values
once all the shifts are fixed. The same finite set suffices for every variable. -/
theorem finite_dependence (t : T I) (b : I → W) (s : ℝ) :
    ∃ D : Finset ℝ, ∀ w : I → W, (∀ i, (w i).r = (b i).r) →
      (∀ i, ∀ d ∈ D, (w i).f d = (b i).f d) →
      (t.eval w).r = (t.eval b).r ∧ (t.eval w).f s = (t.eval b).f s := by
  classical
  induction t generalizing s with
  | var i =>
    exact ⟨{s}, fun _ hr hf => ⟨hr i, hf i s (Finset.mem_singleton_self s)⟩⟩
  | zero => exact ⟨∅, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | neg x ih =>
    obtain ⟨D, hD⟩ := ih (s - (x.eval b).r)
    refine ⟨D, fun w hr hf => ?_⟩
    obtain ⟨hu, hv⟩ := hD w hr hf
    simp [eval, hu, hv]
  | add x y hx hy =>
    obtain ⟨D, hD⟩ := hx s
    obtain ⟨E, hE⟩ := hy (s + (x.eval b).r)
    refine ⟨D ∪ E, fun w hr hf => ?_⟩
    obtain ⟨hu, hv⟩ := hD w hr (fun i d hd => hf i d (Finset.mem_union_left E hd))
    obtain ⟨hu', hv'⟩ := hE w hr (fun i d hd => hf i d (Finset.mem_union_right D hd))
    simp [eval, hu, hv, hu', hv']
  | sup x y hx hy | inf x y hx hy =>
    obtain ⟨D, hD⟩ := hx s
    obtain ⟨E, hE⟩ := hy s
    refine ⟨D ∪ E, fun w hr hf => ?_⟩
    obtain ⟨hu, hv⟩ := hD w hr (fun i d hd => hf i d (Finset.mem_union_left E hd))
    obtain ⟨hu', hv'⟩ := hE w hr (fun i d hd => hf i d (Finset.mem_union_right D hd))
    simp [eval, hu, hv, hu', hv']

/-- At any chosen point, a constant fibre records the linear coefficient of a
term on a sufficiently short interval to the right of zero. -/
theorem germ_at (t : T I) (b : I → W) (w : ℝ → I → W)
    (hc : ∀ i s, (b i).f s = (b i).f 0)
    (hw : ∀ i ε, 0 < ε → (w ε i).r = (b i).r + ε * (b i).f 0) (s : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
      (t.eval (w ε)).r = (t.eval b).r + ε * (t.eval b).f s := by
  induction t generalizing s with
  | var i =>
    refine ⟨1, one_pos, fun ε hε _ => ?_⟩
    simp only [eval, hc i s, hw i ε hε]
  | zero => exact ⟨1, one_pos, fun _ _ _ => by simp [eval]⟩
  | neg x ih =>
    obtain ⟨δ, hδ, h⟩ := ih (s - (x.eval b).r)
    refine ⟨δ, hδ, fun ε hε hd => ?_⟩
    simp only [eval, W.r_neg, W.f_neg, h ε hε hd, neg_add, mul_neg]
  | add x y hx hy =>
    obtain ⟨δ, hδ, h⟩ := hx s
    obtain ⟨η, hη, k⟩ := hy (s + (x.eval b).r)
    refine ⟨min δ η, lt_min hδ hη, fun ε hε hmin => ?_⟩
    obtain ⟨hd, he⟩ := lt_min_iff.mp hmin
    simp only [eval, W.r_add, W.f_add, h ε hε hd, k ε hε he, mul_add]
    exact add_add_add_comm _ _ _ _
  | sup x y hx hy =>
    obtain ⟨δ, hδ, h⟩ := hx s
    obtain ⟨η, hη, k⟩ := hy s
    obtain ⟨ρ, hρ, p⟩ := tilt_pair (x.eval b).r ((x.eval b).f s)
      (y.eval b).r ((y.eval b).f s)
    refine ⟨min (min δ η) ρ, lt_min (lt_min hδ hη) hρ, fun ε hε hmin => ?_⟩
    obtain ⟨hu, hp⟩ := lt_min_iff.mp hmin
    obtain ⟨hd, he⟩ := lt_min_iff.mp hu
    simp only [eval, W.r_sup, W.f_sup, h ε hε hd, k ε hε he]
    exact (p ε hε hp).1
  | inf x y hx hy =>
    obtain ⟨δ, hδ, h⟩ := hx s
    obtain ⟨η, hη, k⟩ := hy s
    obtain ⟨ρ, hρ, p⟩ := tilt_pair (x.eval b).r ((x.eval b).f s)
      (y.eval b).r ((y.eval b).f s)
    refine ⟨min (min δ η) ρ, lt_min (lt_min hδ hη) hρ, fun ε hε hmin => ?_⟩
    obtain ⟨hu, hp⟩ := lt_min_iff.mp hmin
    obtain ⟨hd, he⟩ := lt_min_iff.mp hu
    simp only [eval, W.r_inf, W.f_inf, h ε hε hd, k ε hε he]
    exact (p ε hε hp).2

/-- The right affine germ at the origin. -/
theorem germ (t : T I) (b : I → W) (w : ℝ → I → W)
    (hc : ∀ i s, (b i).f s = (b i).f 0)
    (hw : ∀ i ε, 0 < ε → (w ε i).r = (b i).r + ε * (b i).f 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
      (t.eval (w ε)).r = (t.eval b).r + ε * (t.eval b).f 0 :=
  germ_at t b w hc hw 0

end K1254.T
