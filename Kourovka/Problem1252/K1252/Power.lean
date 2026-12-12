import K1252.Test

set_option autoImplicit false
noncomputable section
namespace K1252
variable {ι : Type} {D E : Type} [LinearOrder D] [LinearOrder E]
  {X : ι → Perm D} {Y : ι → Perm E} {p : D} {q : E} {L : ℕ}

theorem walk_pow_le (X : ι → Perm D) (p : D) (w : FreeGroup ι) (n : ℕ) :
    walk X p (w ^ (n+1)) ≤ p ↔ walk X p w ≤ p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1), walk_mul]
    constructor
    · intro h
      by_contra hn
      have hlt : p < walk X p (w ^ (n+1)) := lt_of_not_ge (mt ih.mp hn)
      exact hn (((walk_le X _ _ w).mpr hlt.le).trans h)
    · intro h
      exact ((walk_le X _ _ w).mpr (ih.mpr h)).trans h

theorem Agree.zpow (h : Agree L X p Y q) (w : FreeGroup ι) (hw : wlen w ≤ L) (k : ℤ) :
    walk X p (w ^ k) ≤ p ↔ walk Y q (w ^ k) ≤ q := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    cases n with
    | zero => simp
    | succ n => rw [walk_pow_le, walk_pow_le]; exact h _ hw
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, walk_pow_le, walk_pow_le]
    exact h _ (by simpa only [wlen_inv] using hw)

theorem short_word {w : FreeGroup ι} (hw : wlen w ≤ 1) :
    w = 1 ∨ ∃ i, w = FreeGroup.of i ∨ w = (FreeGroup.of i)⁻¹ := by
  letI : DecidableEq ι := Classical.decEq ι
  have h : w.toWord.length ≤ 1 := hw
  have e := FreeGroup.mk_toWord (x := w)
  cases t : w.toWord with
  | nil => rw [t] at e; exact Or.inl e.symm
  | cons a as =>
    rw [t] at e h
    have : as = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
    subst as
    obtain ⟨i,b⟩ := a
    cases b
    · exact Or.inr ⟨i, Or.inr e.symm⟩
    · exact Or.inr ⟨i, Or.inl e.symm⟩

theorem word_of_subsingleton [Subsingleton ι] (w : FreeGroup ι) :
    w = 1 ∨ ∃ i, ∃ k : ℤ, w = FreeGroup.of i ^ k := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    left
    induction w using FreeGroup.induction_on with
    | one => rfl
    | of i => exact isEmptyElim i
    | inv_of i _ => exact isEmptyElim i
    | mul u v hu hv => rw [hu,hv,mul_one]
  | inr he =>
    obtain ⟨i⟩ := he
    refine Or.inr ⟨i,?_⟩
    induction w using FreeGroup.induction_on with
    | one => exact ⟨0, (zpow_zero _).symm⟩
    | of j => exact ⟨1, by rw [zpow_one, Subsingleton.elim j i]⟩
    | inv_of j _ => exact ⟨-1, by rw [zpow_neg_one, Subsingleton.elim j i]⟩
    | mul u v hu hv =>
      obtain ⟨a,ha⟩ := hu
      obtain ⟨b,hb⟩ := hv
      exact ⟨a+b, by rw [zpow_add, ha, hb]⟩

end K1252
