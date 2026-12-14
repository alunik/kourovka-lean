import K516.GraphReflect

/-!
Faithfulness for the graph presentation. Signs encode generators and inverses.
The image of the all-ones vector records which letters can be commuted to the
front. This gives a cancellation argument directly in the presented group.
-/

noncomputable section
namespace K516.Graph

open scoped commutatorElement

variable {ι : Type} (R : ι → ι → Prop)

abbrev GroupOf := PresentedGroup (commRels R)

def letter (a : Sign ι) : GroupOf R :=
  if a.2 then PresentedGroup.of a.1 else (PresentedGroup.of a.1)⁻¹

theorem letter_flip (a : Sign ι) : letter R (flip a) = (letter R a)⁻¹ := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [letter, flip]

theorem of_comm {i j : ι} (h : R i j) :
    Commute (PresentedGroup.of i : GroupOf R) (PresentedGroup.of j) := by
  have hc : ⁅FreeGroup.of i, FreeGroup.of j⁆ ∈ commRels R := ⟨i, j, h, rfl⟩
  have hm := PresentedGroup.one_of_mem hc
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at hm
  exact hm

theorem letter_comm {a b : Sign ι} (h : edge R a.1 b.1) :
    Commute (letter R a) (letter R b) := by
  have hom : Commute (PresentedGroup.of a.1 : GroupOf R) (PresentedGroup.of b.1) :=
    h.2.elim (of_comm R) (fun h' => (of_comm R h').symm)
  unfold letter
  split <;> split
  · exact hom
  · exact hom.inv_right
  · exact hom.inv_left
  · exact hom.inv_left.inv_right

def word (w : List (Sign ι)) : GroupOf R := (w.map (letter R)).prod

@[simp] theorem word_nil : word R [] = 1 := rfl
@[simp] theorem word_cons (a : Sign ι) (w : List (Sign ι)) :
    word R (a :: w) = letter R a * word R w := rfl

theorem word_surjective : Function.Surjective (word R) := by
  intro g
  obtain ⟨g, rfl⟩ := PresentedGroup.mk_surjective (commRels R) g
  induction g using FreeGroup.induction_on with
  | one => exact ⟨[], (map_one _).symm⟩
  | of i => exact ⟨[(i, true)], by rw [word_cons, word_nil, mul_one]; rfl⟩
  | inv_of i _ => exact ⟨[(i, false)], by rw [word_cons, word_nil, mul_one, map_inv]; rfl⟩
  | mul x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u ++ v, by rw [map_mul, ← hu, ← hv]; simp [word]⟩

variable [Fintype ι]

private def rep : GroupOf R →* (Module.End ℂ (Space ι))ˣ :=
  PresentedGroup.toGroup (f := fun i => action R (i, true)) (by
    rintro _ ⟨i, j, h, rfl⟩
    rw [map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      commutatorElement_eq_one_iff_commute]
    by_cases e : i = j
    · subst j
      exact Commute.refl _
    exact action_comm R ⟨e, Or.inl h⟩)

private theorem rep_of (i : ι) : rep R (PresentedGroup.of i) = action R (i, true) :=
  PresentedGroup.toGroup.of _

private theorem rep_letter (a : Sign ι) : rep R (letter R a) = action R a := by
  rcases a with ⟨i, b⟩
  cases b
  · change rep R (PresentedGroup.of i)⁻¹ = _
    rw [map_inv, rep_of]
    exact (action_flip R (i, true)).symm
  · exact rep_of R i

private def state (g : GroupOf R) : Space ι := (rep R g).val 1

private theorem state_one : state R 1 = 1 := by
  unfold state
  rw [map_one (rep R)]
  rfl

private theorem state_cons (a : Sign ι) (w : List (Sign ι)) :
    state R (word R (a :: w)) = (action R a).val (state R (word R w)) := by
  unfold state
  rw [word_cons, map_mul, rep_letter]
  rfl

/-- Each peak exposes a prefix, whose removal shortens the available word bound. -/
private def tracked (n : ℕ) (g : GroupOf R) : Prop :=
  Positive (state R g) ∧
  (state R g = 1 → g = 1) ∧
  ∀ a, Peak R (state R g) a →
    ∃ w : List (Sign ι), w.length < n ∧ g = letter R a * word R w

private theorem tracked_one (n : ℕ) : tracked R n 1 := by
  unfold tracked
  rw [state_one]
  refine ⟨?_, fun _ => rfl, fun a h => (no_peak_one R a h).elim⟩
  intro b
  change 0 < (1 : ℂ).re
  simp

private theorem tracked_word (n : ℕ) (w : List (Sign ι)) (hw : w.length ≤ n) :
    tracked R n (word R w) := by
  induction n generalizing w with
  | zero =>
    have e : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    rw [e, word_nil]
    exact tracked_one R _
  | succ n ih =>
    cases w with
    | nil => exact tracked_one R _
    | cons a w =>
      have len : w.length ≤ n := Nat.le_of_succ_le_succ hw
      obtain ⟨hp, -, hs⟩ := ih w len
      by_cases h : Peak R (state R (word R w)) (flip a)
      · obtain ⟨u, hu, he⟩ := hs _ h
        have cancel : word R (a :: w) = word R u := by
          rw [word_cons, he, letter_flip, mul_inv_cancel_left]
        rw [cancel]
        obtain ⟨hp', hi', hs'⟩ := ih u hu.le
        refine ⟨hp', hi', ?_⟩
        intro b hb
        obtain ⟨v, hv, hv'⟩ := hs' b hb
        exact ⟨v, Nat.lt_succ_of_lt hv, hv'⟩
      obtain ⟨hp', ha, hs'⟩ := action_step R hp h
      unfold tracked
      rw [state_cons]
      refine ⟨hp', ?_, ?_⟩
      · intro e
        rw [e] at ha
        exact (no_peak_one R a ha).elim
      · intro b hb
        rcases hs' b hb with rfl | ⟨he, hb'⟩
        · exact ⟨w, Nat.lt_succ_of_le len, rfl⟩
        obtain ⟨v, hv, hv'⟩ := hs b hb'
        refine ⟨a :: v, Nat.succ_lt_succ hv, ?_⟩
        rw [word_cons, hv', ← mul_assoc, (letter_comm R he).eq, mul_assoc, word_cons]

private theorem rep_injective : Function.Injective (rep R) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  obtain ⟨w, rfl⟩ := word_surjective R g
  apply (tracked_word R w.length w le_rfl).2.1
  unfold state
  rw [hg]
  rfl

theorem linear : ComplexLinear (GroupOf R) := by
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ (Space ι))
  refine ⟨Module.finrank ℂ (Space ι), (Units.map e.toMonoidHom).comp (rep R), ?_⟩
  intro x y h
  exact rep_injective R (Units.ext (e.injective (congrArg Units.val h)))

end K516.Graph

/-- Every right-angled Artin group on a finite graph is complex linear. -/
theorem K516.linear_graph {ι : Type} [Fintype ι] (R : ι → ι → Prop) :
    K516.ComplexLinear (PresentedGroup (K516.commRels R)) :=
  K516.Graph.linear R

