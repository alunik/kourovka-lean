import K148.Basic

/-! A short relation fixing a ray obstructs the two inequalities.
The lattice calculation uses a separate cone for each signed generator. -/
noncomputable section
namespace K148

private theorem word_cons (s : Bool × Bool) (L : List (Bool × Bool)) :
    FreeGroup.mk (s :: L) = FreeGroup.mk [s] * FreeGroup.mk L := rfl

/-- For a horizontal shear the first coordinate dominates, and for a vertical
shear the second dominates. The sign of the letter records relative signs. -/
private def cone (s : Bool × Bool) (z : Z) : Prop :=
  let major := if s.1 then z.2 else z.1
  let minor := if s.1 then z.1 else z.2
  let signedMinor := if s.2 then minor else -minor
  (0 < signedMinor ∧ signedMinor < major) ∨ (major < signedMinor ∧ signedMinor < 0)

private def shear : Bool × Bool → Z → Z
  | (false, true), (x, y) => (x + 3*y, y)
  | (false, false), (x, y) => (x - 3*y, y)
  | (true, true), (x, y) => (x, y + 3*x)
  | (true, false), (x, y) => (x, y - 3*x)

private theorem lattice_letter (s : Bool × Bool) (z : Z) :
    lattice (FreeGroup.mk [s]) z = shear s z := by
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;> rfl

private theorem cone_step (s t : Bool × Bool) (z : Z)
    (h : s.1 = t.1 → s.2 = t.2) (hz : cone t z) : cone s (shear s z) := by
  rcases s with ⟨a, b⟩
  rcases t with ⟨c, d⟩
  rcases z with ⟨x, y⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [cone, shear] at h hz ⊢ <;> omega

private theorem cone_of_reduced (s : Bool × Bool) (L : List (Bool × Bool))
    (h : FreeGroup.IsReduced (s :: L)) : cone s (lattice (FreeGroup.mk (s :: L)) p) := by
  induction L generalizing s with
  | nil =>
    rw [lattice_letter]
    rcases s with ⟨a, b⟩
    cases a <;> cases b <;> norm_num [cone, shear, p]
  | cons t L ih =>
    obtain ⟨hst, ht⟩ := FreeGroup.isReduced_cons_cons.mp h
    rw [word_cons, map_mul, Equiv.Perm.mul_apply, lattice_letter]
    exact cone_step s t _ hst (ih t ht)

/-- The distinguished lattice point has trivial stabilizer in the free group. -/
theorem lattice_moves (w : F) (hw : w ≠ 1) : lattice w p ≠ p := by
  have hr := FreeGroup.isReduced_toWord (x := w)
  rw [← FreeGroup.mk_toWord (x := w)]
  cases e : w.toWord with
  | nil => exact (hw (FreeGroup.toWord_eq_nil_iff.mp e)).elim
  | cons s L =>
    rw [e] at hr
    intro h
    have hc := cone_of_reduced s L hr
    rw [h] at hc
    rcases s with ⟨a, b⟩
    cases a <;> cases b <;> norm_num [cone, p] at hc

private def move {d : ℕ} (b : ℝ ≃o ℝ) (w : F) (y : Space d) : Space d :=
  (fun i => line b w (y.1 i), lattice w y.2)

private theorem move_one {d : ℕ} (b : ℝ ≃o ℝ) (y : Space d) : move b 1 y = y := by
  simp only [move, map_one]
  rfl

private theorem move_mul {d : ℕ} (b : ℝ ≃o ℝ) (v w : F) (y : Space d) :
    move b (v * w) y = move b v (move b w y) := by
  simp only [move, map_mul]
  rfl

private def Change {d : ℕ} (b : ℝ ≃o ℝ) (f : Space d → ℝ) (w : F) (k : ℝ) : Prop :=
  ∀ y : Space d, |f (move b w y) - f y| ≤ k

private theorem change_inv {d : ℕ} {b : ℝ ≃o ℝ} {f : Space d → ℝ} {w : F}
    (h : Change b f w 1) : Change b f w⁻¹ 1 := by
  intro y
  rw [abs_sub_comm]
  have hi := h (move b w⁻¹ y)
  rwa [← move_mul, mul_inv_cancel, move_one] at hi

private theorem change_mul {d : ℕ} {b : ℝ ≃o ℝ} {f : Space d → ℝ} {v w : F} {k m : ℝ}
    (hv : Change b f v k) (hw : Change b f w m) : Change b f (v * w) (k + m) := by
  intro y
  rw [move_mul]
  exact (abs_sub_le _ (f (move b w y)) _).trans (add_le_add (hv _) (hw y))

private theorem change_word {d : ℕ} {b : ℝ ≃o ℝ} {f : Space d → ℝ}
    (h : ∀ i : Bool, Change b f (FreeGroup.of i) 1) (L : List (Bool × Bool)) :
    Change b f (FreeGroup.mk L) L.length := by
  induction L with
  | nil =>
    intro y
    simp [← FreeGroup.one_eq_mk, move_one]
  | cons s L ih =>
    have hs : Change b f (FreeGroup.mk [s]) 1 := by
      rcases s with ⟨i, _ | _⟩
      · exact change_inv (h i)
      · exact h i
    rw [word_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
    exact change_mul hs ih

/-- Any feasible test of height n excludes relations shorter than n on the ray. -/
theorem test_moves (b : ℝ ≃o ℝ) (a : ℝ) (n : ℕ) (h : Test b a n) : Moves b a n := by
  obtain ⟨d, _, q, hq, f, _, _, hf, hU, hV⟩ := h
  have hgen : ∀ i : Bool, Change b f (FreeGroup.of i) 1 := by
    rintro (_ | _) ⟨x, z⟩
    · simpa [move, line, lattice, T] using hU x z
    · simpa [move, line, lattice] using hV x z
  intro w hw hlen
  by_contra! hfix
  have htuple : (fun i => line b w (q i)) = q := funext fun i => hfix _ (hq i)
  have hbound := change_word hgen w.toWord (q, p)
  rw [FreeGroup.mk_toWord] at hbound
  change |f ((fun i => line b w (q i)), lattice w p) - f (q, p)| ≤ (FreeGroup.norm w : ℝ)
    at hbound
  rw [htuple, hf, hf, ite_eq_right (lattice_moves w hw), ite_eq_left rfl, zero_sub,
    abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hbound
  exact (not_le_of_gt (Nat.cast_lt.mpr hlen)) hbound

end K148
