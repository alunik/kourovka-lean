import K2179.Periodic
import K2179.Repeat

/-!
# Changing one parameter at matched tile centres

One label radius, independent of the assigned parameter, suffices for
a fixed word on a bounded stretch. The same radius works for all
iterations whose input trajectory stays in that stretch.
-/

namespace K2179.Stages

open K2179.Recurrence K2179.Selectors K2179.Units
noncomputable section

variable {f : ℤ → Line} {M L : ℝ} {r s : ℕ} {a b : ℤ}

/-- The physical coordinate with local coordinate t at the signed midpoint. -/
def frame (a : ℤ) (t : ℝ) : ℝ :=
  (a : ℝ) / 2 + if ternary a then t else -t

def unframe (a : ℤ) (x : ℝ) : ℝ :=
  if ternary a then x - (a : ℝ) / 2 else (a : ℝ) / 2 - x

@[simp] theorem frame_unframe (a : ℤ) (x : ℝ) : frame a (unframe a x) = x := by
  cases h : ternary a <;> simp [frame, unframe, h]

@[simp] theorem unframe_frame (a : ℤ) (x : ℝ) : unframe a (frame a x) = x := by
  cases h : ternary a <;> simp [frame, unframe, h]

theorem abs_unframe (a : ℤ) (x : ℝ) : |unframe a x| = |x - (a : ℝ) / 2| := by
  unfold unframe
  split
  · rfl
  · exact abs_sub_comm _ _

theorem AtCentres.enlarge (h : AtCentres f M r) (hs : r ≤ s) : AtCentres f M s := by
  intro i j x hx
  obtain ⟨ht, hc⟩ := h i j x hx
  exact ⟨fun e => ht ⟨e.1, fun k hk => e.2 k (hk.trans hs)⟩,
    fun e => hc ⟨e.1, fun k hk => e.2 k (hk.trans hs)⟩⟩

theorem AtCentres.restrict (h : AtCentres f M r) (hl : L ≤ M) : AtCentres f L r :=
  fun i j x hx => h i j x (hx.trans hl)

theorem AtCentres.inv (h : AtCentres f (L + M) r) (hd : ∀ i x, |f i x - x| ≤ L) :
    AtCentres (fun i => (f i)⁻¹) M r := by
  intro i j x hx
  have hy := (abs_sub_le ((f i)⁻¹ x) x ((i : ℝ) / 2)).trans
    (add_le_add (Barriers.inv_displacement (hd i) x) hx)
  obtain ⟨ht, hc⟩ := h i j _ hy
  have cancel (k : ℤ) (z : ℝ) : f k ((f k)⁻¹ z) = z := (f k).apply_symm_apply z
  constructor
  · intro e
    apply (f j).injective
    rw [cancel, ht e, cancel]
  · intro e
    apply (f j).injective
    rw [cancel, hc e, cancel]

/-- A single radius works for all letters, read at their actual inputs. -/
theorem AtCentres.eval {α : Type*} {F : ℤ → α → Line} {w : List α}
    (h : ∀ i, AtCentres (fun a => F a i) (L + M) r)
    (hd : ∀ i, Barriers.Budget (F i) w L) :
    AtCentres (fun a => Barriers.eval (F a) w) M r := by
  induction w with
  | nil => exact fun _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | cons i t ih =>
    have ht : ∀ a, Barriers.Budget (F a) t L :=
      fun a x p q he => hd a x (i :: p) q (by rw [List.cons_append, he])
    intro a b x hx
    have hy := (abs_sub_le (Barriers.eval (F a) t x) x ((a : ℝ) / 2)).trans
      (add_le_add (ht a x [] t (List.nil_append _)) hx)
    obtain ⟨d, c⟩ := ih ht a b x hx
    obtain ⟨di, ci⟩ := h i a b _ hy
    constructor
    · intro e
      rw [Barriers.eval_cons, Barriers.eval_cons, d e, di e]
    · intro e
      rw [Barriers.eval_cons, Barriers.eval_cons, c e, ci e]

/-- Equality in local coordinates, with the direction of each chart
chosen from its own sign. -/
theorem AtCentres.oriented (h : AtCentres f M r)
    (hw : word ternary r ⟨a, ternary a⟩ = word ternary r ⟨b, ternary b⟩)
    {t : ℝ} (ht : |t| ≤ M) :
    f b (frame b t) = frame b (unframe a (f a (frame a t))) := by
  have hx : |frame a t - (a : ℝ) / 2| ≤ M := by
    rw [← abs_unframe, unframe_frame]
    exact ht
  obtain ⟨hd, hc⟩ := h a b _ hx
  have hs : Same ternary r a b := word_same hw
  rcases hs with e | e
  · have hf (u : ℝ) : frame b u = frame a u + ((b : ℝ) - a) / 2 := by
      unfold frame
      rw [e.center]
      ring
    rw [hf, hd e, hf, frame_unframe]
  · have hf (u : ℝ) : frame b u = ((b : ℝ) + a) / 2 - frame a u := by
      unfold frame
      rw [e.center]
      cases h' : ternary b <;> simp <;> ring
    rw [hf, hc e, hf, frame_unframe]

/-- Transport all integer powers. The bound is only required at the
source centre. No label radius depends on the exponent. -/
theorem AtCentres.powers (h : AtCentres f M r)
    (hw : word ternary r ⟨a, ternary a⟩ = word ternary r ⟨b, ternary b⟩)
    {t : ℝ} (inside : ∀ n : ℤ, |(f a ^ n) (frame a t) - (a : ℝ) / 2| ≤ M) (n : ℤ) :
    (f b ^ n) (frame b t) = frame b (unframe a ((f a ^ n) (frame a t))) := by
  have step (k : ℤ) :
      f b (frame b (unframe a ((f a ^ k) (frame a t)))) =
        frame b (unframe a ((f a ^ (k+1)) (frame a t))) := by
    have bound : |unframe a ((f a ^ k) (frame a t))| ≤ M := by
      rw [abs_unframe]
      exact inside k
    rw [h.oriented hw bound, frame_unframe, Barriers.power_step]
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero, zpow_zero]
    change frame b t = frame b (unframe a (frame a t))
    rw [unframe_frame]
  | succ n ih => rw [Barriers.power_step (f b), ih, step]
  | pred n ih =>
    apply (f b).injective
    rw [← Barriers.power_step, step, sub_add_cancel, ih]

namespace Alphabet

variable (A : Alphabet) {G : Grid} {q : Values}

/-- Uniformity in every letter and every possible choice for one tile.
The same parameter is inserted at the two sites being compared. -/
theorem tuple_update (hG : Good G) (hq : Regular q) (M : ℝ) :
    ∃ r : ℕ, ∀ (p : Parameter) (i : Fin A.d),
      AtCentres (fun a => A.tuple G (Function.update q a p) i) M r := by
  obtain ⟨s, hs⟩ := hG.extra_update hq M
  choose k hk using fun i => (A.tuple_rule hG hq i).windows M
  let r := Finset.univ.sup k
  refine ⟨max s r, ?_⟩
  intro p i
  have hi := (hk i).enlarge (s := max s r)
    (le_trans (show k i ≤ r from Finset.le_sup (f := k) (Finset.mem_univ _)) (le_max_right _ _))
  obtain ⟨j, rfl⟩ := A.index.surjective i
  cases j with
  | none =>
    simp only [A.extra]
    exact (hs p).enlarge (le_max_left _ _)
  | some j =>
    rw [A.static] at hi
    simp only [A.static]
    exact hi

theorem signed_update (hG : Good G) (hq : Regular q) (M : ℝ) :
    ∃ r : ℕ, ∀ (p : Parameter) (i : Fin A.d × Bool),
      AtCentres (fun a => A.signed G (Function.update q a p) i) M r := by
  obtain ⟨r, hr⟩ := A.tuple_update hG hq (4 + M)
  refine ⟨r, ?_⟩
  rintro p ⟨i, b⟩
  cases b
  · exact (hr p i).inv (fun a => A.movement G (Function.update q a p) i)
  · exact (hr p i).restrict (by linarith)

/-- A common direct and reflected comparison on the whole M-stretch.
The finite radius is fixed before the arbitrary parameter p is chosen. -/
theorem word_update (hG : Good G) (hq : Regular q) (w : K2179.Word A.d) (M : ℝ) :
    ∃ r : ℕ, ∀ p : Parameter,
      AtCentres (fun a => K2179.eval (A.tuple G (Function.update q a p)) w) M r := by
  obtain ⟨r, hr⟩ := A.signed_update hG hq (w.length * 4 + M)
  refine ⟨r, ?_⟩
  intro p
  have budget (a : ℤ) : Barriers.Budget (A.signed G (Function.update q a p)) w
      (w.length * 4) :=
    Barriers.budget_signed _ (by norm_num)
      (fun i _ => A.movement G (Function.update q a p) i.1) le_rfl
  have h := AtCentres.eval (F := fun a => A.signed G (Function.update q a p))
    (w := w) (L := w.length * 4) (M := M) (hr p) budget
  simpa only [signed, Barriers.eval_free, K2179.eval] using h

/-- Every occurrence of an oriented type reads the same output in
local coordinates, for arbitrary common parameter and all integer powers
whose source trajectory stays on the prescribed stretch. -/
theorem update_powers (hG : Good G) (hq : Regular q) (w : K2179.Word A.d) (M : ℝ) :
    ∃ r : ℕ, ∀ (p : Parameter) (a b : ℤ),
      word ternary r ⟨a, ternary a⟩ = word ternary r ⟨b, ternary b⟩ →
      ∀ t : ℝ, (∀ n : ℤ,
        |(K2179.eval (A.tuple G (Function.update q a p)) w ^ n) (frame a t)
          - (a : ℝ) / 2| ≤ M) → ∀ n : ℤ,
      (K2179.eval (A.tuple G (Function.update q b p)) w ^ n) (frame b t) =
        frame b (unframe a
          ((K2179.eval (A.tuple G (Function.update q a p)) w ^ n) (frame a t))) := by
  obtain ⟨r, hr⟩ := A.word_update hG hq w M
  exact ⟨r, fun p _ _ hw _ hi n => (hr p).powers hw hi n⟩

end Alphabet

#print axioms AtCentres.powers
#print axioms Alphabet.tuple_update
#print axioms Alphabet.signed_update
#print axioms Alphabet.word_update
#print axioms Alphabet.update_powers

end
end K2179.Stages
