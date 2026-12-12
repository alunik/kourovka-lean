import K1411.Height
import K1411.Separation

noncomputable section
namespace K1411

private def pickFlag (s : ℕ → Prop) : V := by
  classical
  exact if h : ∃ n, s n then Finsupp.single h.choose 1 else 0

/-- The basis vector of the marked double coset, or zero outside their union. -/
def flag (g : P) : V := pickFlag (Tagged g)

private lemma tag_left (a : G) {g : P} {n : ℕ} (h : Tagged g n) :
    Tagged (emb a * g) n := by
  obtain ⟨a', b, hc, hb, rfl⟩ := h
  exact ⟨a * a', b, hc, hb, by simp [mul_assoc]⟩

private lemma tag_right {g t : P} {n : ℕ} (hc : t ∈ consts) (hb : t ∈ borel)
    (h : Tagged g n) : Tagged (g * t) n := by
  obtain ⟨a, b, hbc, hbb, rfl⟩ := h
  exact ⟨a, b * t, consts.mul_mem hbc hc, borel.mul_mem hbb hb, mul_assoc _ _ _⟩

theorem flag_left (a : G) (g : P) : flag (emb a * g) = flag g := by
  apply congrArg pickFlag
  funext n
  apply propext
  refine ⟨fun h => ?_, tag_left a⟩
  simpa using tag_left a⁻¹ h

theorem flag_right (g t : P) (hc : t ∈ consts) (hb : t ∈ borel) :
    flag (g * t) = flag g := by
  apply congrArg pickFlag
  funext n
  apply propext
  refine ⟨fun h => ?_, tag_right hc hb⟩
  simpa using tag_right (consts.inv_mem hc) (borel.inv_mem hb) h

theorem flag_mark (n : ℕ) : flag (up (mark n)) = Finsupp.single n 1 := by
  have h : ∃ k, Tagged (up (mark n)) k :=
    ⟨n, 1, 1, consts.one_mem, borel.one_mem, by simp⟩
  unfold flag pickFlag
  rw [dite_eq_left h, ← tagged_mark n _ h.choose_spec]

theorem flag_tilt (n : ℕ) : flag (up (-tilt n)) = 0 := by
  have h : ¬ ∃ k, Tagged (up (-tilt n)) k := by
    rintro ⟨k, hk⟩
    exact not_tagged_tilt n k hk
  unfold flag pickFlag
  exact dite_eq_right h

end K1411
