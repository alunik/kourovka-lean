import K2179.Statement
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Order.PiLex
import Mathlib.Data.Set.Countable
import Mathlib.Tactic

/-! Passage from permanent finite refinements to the required finitely generated
group. In particular the elements being shortened include the extra generator,
and the comparison is made in the generated subgroup's own word metric. -/

namespace K2179
open Filter
open scoped Topology

variable {H : Type} [Group H] {d : ℕ}

theorem vanishing (P : Group.Generators H (Fin d)) (g : H)
    (short : ∀ k : ℕ, ∃ N : ℕ, k * P.wordLength (g ^ N) < N) :
    Tendsto (fun n : ℕ => (P.wordLength (g ^ n) : ℝ) / n) atTop (𝓝 0) := by
  let u (n : ℕ) : ℝ := P.wordLength (g ^ n)
  have sub : Subadditive u := by
    intro m n
    dsimp only [u]
    rw [pow_add]
    exact_mod_cast P.wordLength_mul_le (g ^ m) (g ^ n)
  have pos (n : ℕ) : 0 ≤ u n / n := by unfold u; positivity
  have bound : BddBelow (Set.range fun n : ℕ => u n / n) := by
    exact ⟨0, by rintro _ ⟨n, rfl⟩; exact pos n⟩
  have lim := sub.tendsto_lim bound
  have zero : sub.lim = 0 := by
    refine le_antisymm ?_ (ge_of_tendsto lim (Eventually.of_forall pos))
    by_contra! h
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt h
    obtain ⟨N, hn⟩ := short (k + 1)
    have hN := Nat.zero_lt_of_lt hn
    have a : ((k : ℝ) + 1) * u N < (N : ℝ) := by
      unfold u
      exact_mod_cast hn
    have b : u N / N < 1 / ((k : ℝ) + 1) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
      exact a
    exact (lt_irrefl _) (((sub.lim_le_div bound hN.ne').trans_lt b).trans hk)
  rw [zero] at lim
  exact lim

/-- The same short word works for the whole tail of the sequence. -/
theorem diagonal (S : Scheme H d) :
    ∃ (s : ℕ → Fin d → H) (i : Fin d), (∀ n, s n i ≠ 1) ∧
      ∀ (g : Word d) (k : ℕ), ∃ (N : ℕ) (w : Word d), k * w.length < N ∧
        ∀ᶠ n in atTop, eval (s n) g ^ N = eval (s n) w := by
  classical
  obtain ⟨f, hf⟩ := exists_surjective_nat (Word d × ℕ)
  let St := ↥S.stages
  have step (U : St) (n : ℕ) :
      ∃ V : St, V.val ⊆ U.val ∧ ∃ (N : ℕ) (w : Word d), (f n).2 * w.length < N ∧
        ∀ s ∈ V.val, eval s (f n).1 ^ N = eval s w := by
    obtain ⟨C, hC⟩ := S.refine U U.property (f n).1
    obtain ⟨V, hV, hVU, w, hw, he⟩ := hC ((f n).2 * C + 1)
    exact ⟨⟨V, hV⟩, hVU, _, w, Nat.lt_succ_of_le (Nat.mul_le_mul_left _ hw), he⟩
  choose nextS hnext using step
  obtain ⟨U, hU⟩ := S.start
  let seq : ℕ → St := Nat.rec ⟨U, hU⟩ fun n A => nextS A n
  have nested : Antitone (fun n => (seq n).val) :=
    antitone_nat_of_succ_le fun n => (hnext (seq n) n).1
  choose s hs using fun n => S.inhabited (seq n).val (seq n).property
  obtain ⟨i, hi⟩ := S.marked
  refine ⟨s, i, fun n => hi (seq n).val (seq n).property _ (hs n), ?_⟩
  intro g k
  obtain ⟨n, hn⟩ := hf (g, k)
  obtain ⟨N, w, hkw, he⟩ := (hnext (seq n) n).2
  rw [hn] at hkw he
  exact ⟨N, w, hkw, (eventually_ge_atTop (n+1)).mono fun m hm =>
    he (s m) (nested hm (hs m))⟩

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
  obtain ⟨s, i, hi, htail⟩ := diagonal S
  let φ : FreeGroup (Fin d) →* Ultra H := FreeGroup.lift (marks s)
  let P := Group.Generators.ofFreeGroupHom φ.rangeRestrict φ.rangeRestrict_surjective
  have hP (g : Word d) : (P.wordProd g : Ultra H) = eval (marks s) g := by
    unfold Group.Generators.wordProd P
    rw [Group.Generators.ofFreeGroupHom_lift]
    rfl
  refine ⟨φ.range, inferInstance, inferInstance, ?_, ?_, d, P, ?_⟩
  · refine ⟨φ.rangeRestrict (FreeGroup.of i), 1, ?_⟩
    intro h
    have e : φ (FreeGroup.of i) = 1 := congrArg Subtype.val h
    simp only [φ, FreeGroup.lift_apply_of] at e
    have ev : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), s n i = (1 : H) :=
      Germ.coe_eq.mp e
    obtain ⟨n, hn⟩ := ev.exists
    exact hi n hn
  · intro a b c h
    exact left_ultra left a b c h
  · intro x
    obtain ⟨g, rfl⟩ := P.wordProd_surjective x
    apply vanishing
    intro k
    obtain ⟨N, w, hw, he⟩ := htail g k
    have power : (P.wordProd g) ^ N = P.wordProd w := by
      apply Subtype.ext
      rw [Subgroup.coe_pow, hP, hP, eval_marks, eval_marks]
      exact Germ.coe_eq.mpr (he.filter_mono Nat.hyperfilter_le_atTop)
    refine ⟨N, ?_⟩
    rw [power]
    exact (Nat.mul_le_mul_left k (P.wordLength_wordProd_le w)).trans_lt hw

/-- Compare two different increasing maps at their first rational disagreement. -/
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

/-- This is a reduction. Existence of the line construction remains a premise. -/
theorem answer_of_line (h : LineConstruction) : Question := by
  obtain ⟨d, ⟨S⟩⟩ := h
  obtain ⟨ord, left⟩ := line_order
  exact @from_scheme Line _ d ord left S

#print axioms answer_of_line
end K2179
