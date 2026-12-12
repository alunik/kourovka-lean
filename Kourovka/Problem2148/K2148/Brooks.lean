import K2148.Homogenize
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Data.List.Induction

/-!
# The two-letter Brooks quasimorphism

On a reduced word count adjacent occurrences of the two positive generators
in order, subtracting the count for the inverse word. A product of two reduced
words cancels only at their common boundary. The cancelled segment contributes
nothing to the signed count, leaving three junction errors of size at most one.
-/

namespace K2148

namespace Brooks

open FreeGroup

private abbrev Word := List (Bool × Bool)

private noncomputable def pairScore (x : Bool × Bool) (y : Option (Bool × Bool)) : ℝ :=
  if x = (true, true) ∧ y = some (false, true) then 1 else 0

/-- Number of occurrences of `ab`, including occurrences at the initial letter. -/
private noncomputable def hits : Word → ℝ
  | [] => 0
  | x :: xs => pairScore x xs.head? + hits xs

private noncomputable def score (w : Word) : ℝ := hits w - hits (invRev w)

private theorem hits_append (u v : Word) :
    0 ≤ hits (u ++ v) - hits u - hits v ∧ hits (u ++ v) - hits u - hits v ≤ 1 := by
  induction u with
  | nil => simp [hits]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp [hits, pairScore]
      split <;> simp
    | cons y ys =>
      have e : hits ((x :: y :: ys) ++ v) - hits (x :: y :: ys) =
          hits ((y :: ys) ++ v) - hits (y :: ys) := by
        simp only [List.cons_append, hits, List.head?_cons, add_sub_add_left_eq_sub]
      rw [e]
      exact ih

private theorem score_append (u v : Word) :
    |score (u ++ v) - score u - score v| ≤ 1 := by
  have h := hits_append u v
  have h' := hits_append (invRev v) (invRev u)
  unfold score
  rw [invRev_append]
  exact abs_le.mpr ⟨by linarith only [h.1, h'.2], by linarith only [h.2, h'.1]⟩

private theorem score_invRev (u : Word) : score (invRev u) = -score u := by
  simp only [score, invRev_invRev, neg_sub]

/-- Split two reduced words at the ends of their common cancellation. -/
private theorem cancellation {u v : Word} (hu : IsReduced u) (hv : IsReduced v) :
    ∃ a c b : Word, u = a ++ c ∧ v = invRev c ++ b ∧ reduce (u ++ v) = a ++ b := by
  induction u using List.reverseRecOn generalizing v with
  | nil => exact ⟨[], [], v, rfl, rfl, hv.reduce_eq⟩
  | append_singleton u x ih =>
    cases v with
    | nil =>
      exact ⟨u ++ [x], [], [], by simp, rfl, by simp [hu.reduce_eq]⟩
    | cons y v =>
      by_cases h : x.1 = y.1 → x.2 = y.2
      · have hr : IsReduced ((u ++ [x]) ++ y :: v) := by
          rw [FreeGroup.IsReduced, List.isChain_append]
          exact ⟨hu, hv, by simpa using h⟩
        exact ⟨u ++ [x], [], y :: v, by simp, rfl, hr.reduce_eq⟩
      · have hxy : y = (x.1, !x.2) := by
          obtain ⟨he, hn⟩ := not_imp.mp h
          exact Prod.ext he.symm (Bool.eq_not_iff.mpr fun e => hn e.symm)
        subst y
        have hu' : IsReduced u := hu.infix ⟨[], [x], by simp⟩
        have hv' : IsReduced v := hv.infix ⟨[(x.1, !x.2)], [], by simp⟩
        obtain ⟨a, c, b, ha, hb, hab⟩ := ih hu' hv'
        refine ⟨a, c ++ [x], b, by rw [ha, List.append_assoc], ?_, ?_⟩
        · rw [hb, invRev_append, List.append_assoc]
          rfl
        · rw [List.append_assoc, List.singleton_append]
          exact (reduce.Step.eq (Red.Step.not (x := x.1) (b := x.2))).trans hab

private noncomputable def raw (x : FreeGroup Bool) : ℝ := score x.toWord

private theorem defect (x y : FreeGroup Bool) : |raw (x * y) - raw x - raw y| ≤ 3 := by
  obtain ⟨a, c, b, ha, hb, hab⟩ := cancellation (isReduced_toWord (x := x))
    (isReduced_toWord (x := y))
  have h₁ := abs_le.mp (score_append a c)
  have h₂ := abs_le.mp (score_append (invRev c) b)
  have h₃ := abs_le.mp (score_append a b)
  rw [score_invRev] at h₂
  unfold raw
  rw [toWord_mul, hab, ha, hb]
  exact abs_le.mpr
    ⟨by linarith only [h₁.2, h₂.2, h₃.1],
     by linarith only [h₁.1, h₂.1, h₃.2]⟩

private def block : Word :=
  [(true, true), (false, true), (true, false), (false, false)]

private def comm : FreeGroup Bool :=
  of true * of false * (of true)⁻¹ * (of false)⁻¹

private theorem comm_word : comm.toWord = block := by rfl

private theorem cyclic : IsCyclicallyReduced block := by
  simp [block, IsCyclicallyReduced]

private theorem hits_block (w : Word) : hits (block ++ w) = 1 + hits w := by
  simp [block, hits, pairScore]

private theorem hits_inv_block (w : Word) : hits (invRev block ++ w) = hits w := by
  simp [block, invRev, hits, pairScore]

private theorem powers (n : ℕ) : raw (comm ^ n) = n := by
  rw [raw, toWord_pow, comm_word, (cyclic.flatten_replicate n).isReduced.reduce_eq, score]
  have h₁ : hits (List.replicate n block).flatten = n := by
    induction n with
    | zero => simp [hits]
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, hits_block, ih, Nat.cast_succ, add_comm]
  have h₂ : hits (invRev (List.replicate n block).flatten) = 0 := by
    clear h₁
    induction n with
    | zero => simp [hits]
    | succ n ih =>
      rw [List.replicate_succ', List.flatten_concat, invRev_append, hits_inv_block, ih]
  rw [h₁, h₂, sub_zero]

end Brooks

open Brooks in
/-- The two-letter Brooks count, homogenized and normalized on the commutator. -/
theorem brooks : ∃ q : FreeGroup Bool → ℝ, ∃ D : ℝ, HQ q D ∧
    q (FreeGroup.of true * FreeGroup.of false *
      (FreeGroup.of true)⁻¹ * (FreeGroup.of false)⁻¹) = 1 := by
  obtain ⟨q, hq, herr⟩ := homogenize defect
  refine ⟨q, 4 * 3, hq, ?_⟩
  change q Brooks.comm = 1
  apply eq_of_nat_mul_bound (B := 3)
  intro n
  rw [mul_sub, mul_one]
  simpa only [powers] using herr Brooks.comm n

end K2148
