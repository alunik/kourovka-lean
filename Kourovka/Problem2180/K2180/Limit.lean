import K2180.Statement
import Mathlib

/-! Diagonal construction for 21.80. The ultraproduct notation and line order
are adapted from the 21.79 formalization by Nilradical. -/
open Filter
namespace K2180

abbrev Word (d : ℕ) := List (Fin d × Bool)
abbrev Line := ℝ ≃o ℝ
variable {H : Type} [Group H] {d : ℕ}

def eval (s : Fin d → H) (w : Word d) : H := FreeGroup.lift s (FreeGroup.mk w)

/-- A stage supplies a nonempty collection of future markings. The
refinement law is needed only if the tested word can move a point. -/
structure Scheme (H : Type) [Group H] (d : ℕ) where
  stages : Set (Set (Fin d → H))
  start : stages.Nonempty
  inhabited : ∀ U ∈ stages, U.Nonempty
  mark : Fin d
  marked : ∀ U ∈ stages, ∀ s ∈ U, s mark ≠ 1
  refine : ∀ U ∈ stages, ∀ g : Word d, ∀ s ∈ U, eval s g ≠ 1 →
    ∃ V ∈ stages, V ⊆ U ∧ ∃ w : Word d,
      ∀ t ∈ V, eval t g = eval t w * t mark * (eval t w)⁻¹

theorem diagonal (S : Scheme H d) :
    ∃ s : ℕ → Fin d → H, (∀ n, s n S.mark ≠ 1) ∧
      ∀ g : Word d, (∀ᶠ n in atTop, eval (s n) g = 1) ∨
        ∃ w : Word d, ∀ᶠ n in atTop,
          eval (s n) g = eval (s n) w * s n S.mark * (eval (s n) w)⁻¹ := by
  classical
  obtain ⟨f, hf⟩ := exists_surjective_nat (Word d)
  let St := ↥S.stages
  have step (U : St) (n : ℕ) :
      ∃ V : St, V.val ⊆ U.val ∧ ((∀ t ∈ V.val, eval t (f n) = 1) ∨
        ∃ w : Word d, ∀ t ∈ V.val, eval t (f n) = eval t w * t S.mark * (eval t w)⁻¹) := by
    by_cases h : ∀ t ∈ U.val, eval t (f n) = 1
    · exact ⟨U, Set.Subset.rfl, Or.inl h⟩
    push Not at h
    obtain ⟨s, hs, hn⟩ := h
    obtain ⟨V, hV, hVU, hw⟩ := S.refine U.val U.property (f n) s hs hn
    exact ⟨⟨V, hV⟩, hVU, Or.inr hw⟩
  choose nextS hnext using step
  obtain ⟨U, hU⟩ := S.start
  let seq : ℕ → St := Nat.rec ⟨U, hU⟩ fun n A => nextS A n
  have nested : Antitone (fun n => (seq n).val) :=
    antitone_nat_of_succ_le fun n => (hnext (seq n) n).1
  choose s hs using fun n => S.inhabited (seq n).val (seq n).property
  refine ⟨s, fun n => S.marked _ (seq n).property _ (hs n), ?_⟩
  intro g
  obtain ⟨n, rfl⟩ := hf g
  rcases (hnext (seq n) n).2 with he | ⟨w, he⟩
  · exact Or.inl ((eventually_ge_atTop (n+1)).mono fun m hm => he (s m) (nested hm (hs m)))
  · exact Or.inr ⟨w, (eventually_ge_atTop (n+1)).mono fun m hm => he (s m) (nested hm (hs m))⟩

noncomputable abbrev Ultra (H : Type) := Germ (Filter.hyperfilter ℕ : Filter ℕ) H

theorem left_ultra [LinearOrder H] (left : ∀ a b c : H, b ≤ c → a*b ≤ a*c) :
    ∀ a b c : Ultra H, b ≤ c → a*b ≤ a*c := by
  intro a b c
  refine Germ.inductionOn₃ a b c ?_
  intro x y z h
  exact Germ.coe_le.mpr ((Germ.coe_le.mp h).mono fun n hn => left (x n) (y n) (z n) hn)

noncomputable def marks (s : ℕ → Fin d → H) (i : Fin d) : Ultra H :=
  Germ.ofFun (fun n => s n i)

theorem eval_marks (s : ℕ → Fin d → H) (w : Word d) :
    eval (marks s) w = (Germ.ofFun (fun n => eval (s n) w) : Ultra H) := by
  induction w with
  | nil => simp [eval]; rfl
  | cons a w ih =>
    rcases a with ⟨i, _ | _⟩ <;>
      simp only [eval, FreeGroup.lift_mk, List.map_cons, List.prod_cons, Bool.cond_false, Bool.cond_true] at ih ⊢ <;>
      rw [ih] <;> rfl

theorem from_scheme [LinearOrder H] (left : ∀ a b c : H, b ≤ c → a*b ≤ a*c)
    (S : Scheme H d) : Question := by
  obtain ⟨s, hi, htail⟩ := diagonal S
  let φ : FreeGroup (Fin d) →* Ultra H := FreeGroup.lift (marks s)
  let P := Group.Generators.ofFreeGroupHom φ.rangeRestrict φ.rangeRestrict_surjective
  have hP (g : Word d) : (P.wordProd g : Ultra H) = eval (marks s) g := by
    unfold Group.Generators.wordProd P
    rw [Group.Generators.ofFreeGroupHom_lift]
    rfl
  let r := φ.rangeRestrict (FreeGroup.of S.mark)
  have hr : (r : Ultra H) = marks s S.mark := FreeGroup.lift_apply_of
  refine ⟨φ.range, inferInstance, inferInstance, ?_,
    Group.fg_of_surjective φ.rangeRestrict_surjective, ?_, ?_⟩
  · refine ⟨r, 1, ?_⟩
    intro h
    have e : marks s S.mark = (1 : Ultra H) := hr.symm.trans (congrArg Subtype.val h)
    have ev : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), s n S.mark = (1 : H) :=
      Germ.coe_eq.mp e
    obtain ⟨n, hn⟩ := ev.exists
    exact hi n hn
  · intro a b c h
    exact left_ultra left a b c h
  · have all (x : φ.range) (hx : x ≠ 1) : ∃ t : φ.range, x = t * r * t⁻¹ := by
      obtain ⟨g, rfl⟩ := P.wordProd_surjective x
      rcases htail g with he | ⟨w, he⟩
      · exfalso
        apply hx
        apply Subtype.ext
        rw [hP, eval_marks]
        exact Germ.coe_eq.mpr (he.filter_mono Nat.hyperfilter_le_atTop)
      · refine ⟨P.wordProd w, ?_⟩
        apply Subtype.ext
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hr, hP, hP,
          eval_marks, eval_marks]
        exact Germ.coe_eq.mpr (he.filter_mono Nat.hyperfilter_le_atTop)
    intro x y hx hy
    obtain ⟨a, rfl⟩ := all x hx
    obtain ⟨b, rfl⟩ := all y hy
    exact ⟨b * a⁻¹, by group⟩

theorem line_order :
    ∃ _ : LinearOrder Line, ∀ a b c : Line, b ≤ c → a * b ≤ a * c := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let read (f : Line) : Lex (ℕ → ℝ) := toLex (fun n => f (e n : ℝ))
  have inj : Function.Injective read := by
    intro f g h
    have hfg : (f : ℝ → ℝ) = g := by
      apply Continuous.ext_on (Rat.denseRange_cast (𝕜 := ℝ)) f.continuous g.continuous
      rintro _ ⟨q, rfl⟩
      obtain ⟨n, rfl⟩ := he q
      exact congrFun (congrArg ofLex h) n
    exact DFunLike.ext _ _ (congrFun hfg)
  let := LinearOrder.lift' read inj
  refine ⟨inferInstance, ?_⟩
  intro a b c h
  change read b ≤ read c at h
  change read (a * b) ≤ read (a * c)
  rcases h.eq_or_lt with h | h
  · rw [inj h]
  · obtain ⟨i, hi, hg⟩ := h
    exact le_of_lt ⟨i, fun j hj => congrArg (⇑a) (hi j hj), a.strictMono hg⟩

theorem answer_of_scheme (S : Scheme Line d) : Question := by
  obtain ⟨ord, left⟩ := line_order
  exact @from_scheme Line _ d ord left S

#print axioms answer_of_scheme
end K2180
