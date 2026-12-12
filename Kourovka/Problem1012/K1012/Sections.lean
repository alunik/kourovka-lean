import K1012.Base

/-!
Adjacent letters of one type combine. The two length inequalities below
are the only properties of the resulting alternating representatives we need.
-/

noncomputable section
open scoped Classical Pointwise
namespace K1012
namespace Sections

variable {A : Tower} {i : ℕ}

private def dirs (w : Word A i) : ℕ :=
  (w.filter (fun t => match t with | .dir _ _ _ => true | .rot _ => false)).length

private def balanced : Word A i → Prop
  | [] => True
  | .rot _ :: w => w.length ≤ 2 * dirs w ∧ 2 * dirs w ≤ w.length + 1
  | .dir _ _ _ :: w => w.length ≤ 2 * dirs w + 1 ∧ 2 * dirs w ≤ w.length

private theorem bounds (w : Word A i) (h : balanced w) :
    w.length ≤ 2 * dirs w + 1 ∧ 2 * dirs w ≤ w.length + 1 := by
  cases w with
  | nil => simp [dirs]
  | cons t w =>
    cases t <;> simp [balanced, dirs] at h ⊢ <;> omega

private theorem cons_balanced (p : Price) (hs : SubPrice p) (t : Tok A i)
    (w : Word A i) (hw : balanced w) :
    ∃ v : Word A i, eval v = eval (t :: w) ∧
      cost p v ≤ cost p (t :: w) ∧ balanced v := by
  cases w with
  | nil =>
    exact ⟨[t], rfl, le_rfl, by cases t <;> simp [balanced, dirs]⟩
  | cons u w =>
    cases t with
    | rot a =>
      cases u with
      | rot b =>
        refine ⟨.rot (a+b) :: w, ?_, ?_, hw⟩
        · simp [eval, letter, A.radd, mul_assoc]
        · simp [cost, price]
      | dir x y e =>
        refine ⟨_, rfl, le_rfl, ?_⟩
        simp [balanced, dirs] at hw ⊢
        omega
    | dir x y e =>
      cases u with
      | rot a =>
        refine ⟨_, rfl, le_rfl, ?_⟩
        simp [balanced, dirs] at hw ⊢
        omega
      | dir u v f =>
        refine ⟨.dir (x+u) (y+v) (e+f) :: w, ?_, ?_, hw⟩
        · simp [eval, letter, A.dadd, mul_assoc]
        · have := hs x y u v
          simp [cost, price]
          omega

private theorem normal_aux (p : Price) (hs : SubPrice p) (w : Word A i) :
    ∃ v : Word A i, eval v = eval w ∧ cost p v ≤ cost p w ∧ balanced v := by
  induction w with
  | nil => exact ⟨[], rfl, le_rfl, trivial⟩
  | cons t w ih =>
    obtain ⟨v, he, hc, hb⟩ := ih
    obtain ⟨u, hu, hcost, hbal⟩ := cons_balanced p hs t v hb
    refine ⟨u, hu.trans ?_, hcost.trans ?_, hbal⟩
    · simp [eval] at he ⊢
      rw [he]
    · simp [cost] at hc ⊢
      exact hc

end Sections
open Sections

/-- A representative with at most one more rotation than directed letters. -/
theorem normal (A : Tower) (i : ℕ) (p : Price) (hs : SubPrice p) (w : Word A i) :
    ∃ v : Word A i, eval v = eval w ∧ cost p v ≤ cost p w ∧
      v.length ≤ 2 * (v.filter (fun t => match t with
        | .dir _ _ _ => true | .rot _ => false)).length + 1 := by
  obtain ⟨v, he, hc, hb⟩ := normal_aux p hs w
  exact ⟨v, he, hc, (bounds v hb).1⟩

namespace Sections

variable {A : Tower} {i : ℕ}

/-- Root shifts accumulate in the order in which the product acts. -/
private def shift : Word A i → Dig A.s i
  | [] => 0
  | .rot a :: w => shift w + a
  | .dir _ _ _ :: w => shift w

/-- A directed letter has at most two nonempty sections. If its image
vanishes, omit that rotation altogether, so it costs nothing. -/
private def emit (A : Tower) (i x y : ℕ) (e : Bit) (j : Dig A.s i) : Word A (i+1) :=
  (if j = 0 then [.dir x y e] else []) ++
  (if j = 1 then if A.om i x y = 0 then [] else [.rot (A.om i x y)] else [])

private theorem emit_act (A : Tower) (i x y : ℕ) (e : Bit) (j : Dig A.s i) (z : X) :
    eval (emit A i x y e j) z =
      if j = 0 then A.D (i+1) x y e z else
      if j = 1 then A.R (i+1) (A.om i x y) z else z := by
  let : Fact (1 < A.s i + 2) := ⟨by omega⟩
  by_cases h0 : j = 0
  · subst j
    simp [emit, eval, letter]
  by_cases h1 : j = 1
  · subst j
    by_cases h : A.om i x y = 0
    · simp [emit, eval, h, A.rzero]
    · simp [emit, eval, letter, h]
  · simp [emit, eval, h0, h1]

private theorem emit_cost (A : Tower) (i x y : ℕ) (e : Bit) (p' : Price)
    (a : Dig A.s i) :
    (∑ j, cost p' (emit A i x y e (j + a))) =
      p' x y + (if A.om i x y = 0 then 0 else 1) := by
  have h (j : Dig A.s i) : cost p' (emit A i x y e (j+a)) =
      (if j = 0 - a then p' x y else 0) +
      (if j = 1 - a then (if A.om i x y = 0 then 0 else 1) else 0) := by
    simp only [emit, ← eq_sub_iff_add_eq]
    split_ifs <;> simp [cost, price]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp

/-- Route each letter using the shift of the suffix on its right. -/
private def child : Word A i → Dig A.s i → Word A (i+1)
  | [], _ => []
  | .rot _ :: w, j => child w j
  | .dir x y e :: w, j => emit A i x y e (j + shift w) ++ child w j

private theorem act (w : Word A i) (j : Dig A.s i) (z : X) :
    eval w (A.pack i (j,z)) = A.pack i (j + shift w, eval (child w j) z) := by
  induction w with
  | nil => simp [eval, shift, child]
  | cons t w ih =>
    have e : eval (t :: w) = letter t * eval w := by simp [eval]
    rw [e, Equiv.Perm.mul_apply, ih]
    cases t with
    | rot a => simp [letter, A.ract, shift, child, add_assoc]
    | dir x y e =>
      have happ (u v : Word A (i+1)) : eval (u ++ v) = eval u * eval v := by
        simp [eval]
      rw [letter, A.dact, shift, child, happ, Equiv.Perm.mul_apply, emit_act]

/-- Adding the length on the left pays for all root letters and charges
exactly two units per directed letter on the right. -/
private theorem child_cost (p p' : Price) (ht : Step A i p p') (w : Word A i) :
    (∑ j, cost p' (child w j)) + w.length ≤ cost p w + 2 * dirs w := by
  induction w with
  | nil => simp [child, cost, dirs]
  | cons t w ih =>
    have c : cost p (t :: w) = price p t + cost p w := by simp [cost]
    rw [c, List.length_cons]
    cases t with
    | rot a =>
      have h : dirs (.rot a :: w) = dirs w := by simp [dirs]
      simp only [price, h, child]
      omega
    | dir x y e =>
      have h : dirs (.dir x y e :: w) = dirs w + 1 := by simp [dirs]
      have happ (u v : Word A (i+1)) : cost p' (u ++ v) = cost p' u + cost p' v := by
        simp [cost]
      simp only [price, h, child, happ, Finset.sum_add_distrib, emit_cost]
      have := ht x y
      omega

private theorem split_word (p p' : Price) (hs : SubPrice p) (ht : Step A i p p')
    (w : Word A i) :
    ∃ (r : Dig A.s i) (c : Dig A.s i → Word A (i+1)),
      (∑ j, cost p' (c j)) ≤ cost p w + 1 ∧
      ∀ j z, eval w (A.pack i (j,z)) = A.pack i (j+r, eval (c j) z) := by
  obtain ⟨v, he, hc, hb⟩ := normal_aux p hs w
  refine ⟨shift v, child v, ?_, ?_⟩
  · have := child_cost p p' ht v
    have := (bounds v hb).2
    omega
  · rw [← he]
    exact act v

end Sections

/-- The root shift and all sections determine a word’s action, with a total
section cost at most one greater than the original cost. -/
theorem decompose (A : Tower) (i : ℕ) (p p' : Price) (hs : SubPrice p)
    (ht : Step A i p p') : Decomp A i p p' := by
  choose root children hc ha using split_word p p' hs ht
  refine ⟨root, children, hc, ?_⟩
  intro w v hr he
  apply Equiv.ext
  intro z
  obtain ⟨⟨j,t⟩, rfl⟩ := (A.pack i).surjective z
  rw [ha w, ha v, hr, he]

end K1012
