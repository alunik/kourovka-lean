import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Commensurable
import Mathlib.Tactic.Group

/-!
# A family of commensurated subgroups of a free group

We number the states from zero to n. The path 0, ..., n is the chosen
spanning tree. The extra b edge goes from n to zero. Chords of opposite
type at zero are omitted, since they give the reverse conjugation rule.
-/

open scoped Pointwise

namespace Caprace.Schreier

abbrev F := FreeGroup Bool
abbrev a : F := FreeGroup.of false
abbrev b : F := FreeGroup.of true

/-- A type specifies the outer conjugating letter, independently of orientation. -/
def axis (s : Bool) : F := if s then a else a⁻¹

@[simp] theorem axis_not (s : Bool) : axis (!s) = (axis s)⁻¹ := by
  cases s <;> simp [axis]

/-- The two trees of positive letters. Child indices are positive edge inputs. -/
inductive Letter (n : ℕ) : Bool → Type
  | root (s : Bool) : Letter n s
  | child (s : Bool) {t : Bool} (y : Letter n t) (i : Fin (n+1))
      (ok : t = s ∨ i ≠ 0) : Letter n s

variable {n : ℕ} {s t : Bool}

def Letter.height : {s : Bool} → Letter n s → ℕ
  | _, .root _ => 1
  | _, .child _ y _ _ => y.height + 1

/-- Arbitrary choices of permutations. The opposite type fixes zero. -/
structure Data (n : ℕ) where
  perm : (s : Bool) → {t : Bool} → Letter n t → Equiv.Perm (Fin (n+1))
  fix : ∀ (s : Bool) {t : Bool} (y : Letter n t), t ≠ s → perm s y 0 = 0

/-- The additional generator b is represented by none. -/
abbrev Gen (n : ℕ) := Option (Σ s, Letter n s)

namespace Data

variable (D : Data n)

def image : {s : Bool} → Letter n s → F
  | s, .root _ => axis s * b ^ (n + 1) * (axis s)⁻¹
  | s, .child _ y i _ =>
    axis s * (b ^ i.val * image y * (b ^ (D.perm s y i).val)⁻¹) * (axis s)⁻¹

def gen : Gen n → F
  | none => b
  | some ⟨_, y⟩ => D.image y

def expand : FreeGroup (Gen n) →* F := FreeGroup.lift D.gen

def K : Subgroup F := D.expand.range

theorem gen_mem (g : Gen n) : D.gen g ∈ D.K :=
  ⟨FreeGroup.of g, FreeGroup.lift_apply_of⟩

theorem b_mem : FreeGroup.of true ∈ D.K := D.gen_mem none

theorem image_mem (y : Letter n s) : D.image y ∈ D.K := D.gen_mem (some ⟨s,y⟩)

theorem image_conj_mem (y : Letter n s) : (axis s)⁻¹ * D.image y * axis s ∈ D.K := by
  cases y with
  | root s =>
    simpa [image, mul_assoc] using D.K.pow_mem D.b_mem (n+1)
  | child s y i ok =>
    have h := D.K.mul_mem (D.K.mul_mem (D.K.pow_mem D.b_mem i.val) (D.image_mem y))
      (D.K.inv_mem (D.K.pow_mem D.b_mem (D.perm s y i).val))
    simpa [image, mul_assoc] using h

/-- Membership in this subgroup means that conjugation in direction s lands in K. -/
def inside (s : Bool) : Subgroup F := (MulAut.conj (axis s))⁻¹ • D.K

theorem inside_iff {g : F} : g ∈ D.inside s ↔ axis s * g * (axis s)⁻¹ ∈ D.K := by
  rw [inside, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
  rfl

theorem wrap_mem (s : Bool) : b ^ (n+1) ∈ D.inside s := by
  rw [inside_iff]
  exact D.image_mem (.root s)

theorem edge_mem (s : Bool) (y : Letter n t) (i : Fin (n+1)) :
    b ^ i.val * D.image y * (b ^ (D.perm s y i).val)⁻¹ ∈ D.inside s := by
  rw [inside_iff]
  by_cases ok : t = s ∨ i ≠ 0
  · exact D.image_mem (.child s y i ok)
  · have ht : t ≠ s := fun h => ok (Or.inl h)
    have hi : i = 0 := by by_contra h; exact ok (Or.inr h)
    have he : s = !t := by cases s <;> cases t <;> simp_all
    rw [hi, D.fix s y ht]
    simp only [Fin.val_zero, pow_zero, one_mul, inv_one, mul_one, he, axis_not, inv_inv]
    exact D.image_conj_mem y

/-- Each state has both a successor and a predecessor for a word g.
For the finite-index argument no faithfulness of the action is needed. -/
private def traverses (s : Bool) (g : F) : Prop :=
  (∀ i : Fin (n+1), ∃ j : Fin (n+1), b ^ i.val * g * (b ^ j.val)⁻¹ ∈ D.inside s) ∧
  (∀ j : Fin (n+1), ∃ i : Fin (n+1), b ^ i.val * g * (b ^ j.val)⁻¹ ∈ D.inside s)

private theorem traverses_b (s : Bool) : D.traverses s b := by
  constructor
  · intro i
    by_cases h : i.val < n
    · refine ⟨⟨i.val+1, by omega⟩, ?_⟩
      simp [pow_succ]
    · refine ⟨0, ?_⟩
      have hi : i.val = n := by omega
      simpa [hi, pow_succ] using D.wrap_mem s
  · intro j
    by_cases h : j.val = 0
    · refine ⟨⟨n, by omega⟩, ?_⟩
      simpa [h, pow_succ] using D.wrap_mem s
    · refine ⟨⟨j.val-1, by omega⟩, ?_⟩
      change b ^ (j.val-1) * b * (b ^ j.val)⁻¹ ∈ _
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j.val)]
      simp

private theorem traverses_gen (s : Bool) (g : Gen n) : D.traverses s (D.gen g) := by
  rcases g with _ | ⟨t,y⟩
  · exact D.traverses_b s
  · constructor
    · exact fun i => ⟨D.perm s y i, D.edge_mem s y i⟩
    · intro j
      obtain ⟨i, rfl⟩ := (D.perm s y).surjective j
      exact ⟨i, D.edge_mem s y i⟩

private theorem traverses_mul {g h : F} (hg : D.traverses s g) (hh : D.traverses s h) :
    D.traverses s (g*h) := by
  constructor
  · intro i
    obtain ⟨j, hj⟩ := hg.1 i
    obtain ⟨k, hk⟩ := hh.1 j
    exact ⟨k, by simpa [mul_assoc] using (D.inside s).mul_mem hj hk⟩
  · intro k
    obtain ⟨j, hj⟩ := hh.2 k
    obtain ⟨i, hi⟩ := hg.2 j
    exact ⟨i, by simpa [mul_assoc] using (D.inside s).mul_mem hi hj⟩

private theorem traverses_inv {g : F} (hg : D.traverses s g) : D.traverses s g⁻¹ := by
  constructor
  · intro i
    obtain ⟨j, hj⟩ := hg.2 i
    exact ⟨j, by simpa [mul_assoc] using (D.inside s).inv_mem hj⟩
  · intro j
    obtain ⟨i, hi⟩ := hg.1 j
    exact ⟨i, by simpa [mul_assoc] using (D.inside s).inv_mem hi⟩

private theorem traverses_expand (s : Bool) (x : FreeGroup (Gen n)) :
    D.traverses s (D.expand x) := by
  induction x using FreeGroup.induction_on with
  | one =>
    rw [map_one]
    exact ⟨fun i => ⟨i, by simp⟩, fun i => ⟨i, by simp⟩⟩
  | of x => simpa only [expand, FreeGroup.lift_apply_of] using D.traverses_gen s x
  | inv_of x ih => rw [map_inv]; exact D.traverses_inv ih
  | mul x y ihx ihy => rw [map_mul]; exact D.traverses_mul ihx ihy

/-- The cosets of the relative intersection have representatives b^(-i). -/
theorem inside_finite (s : Bool) : (D.inside s).IsFiniteRelIndex D.K := by
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, Subgroup.finiteIndex_iff_finite_quotient]
  let rep (i : Fin (n+1)) : D.K := ⟨(b ^ i.val)⁻¹, D.K.inv_mem (D.K.pow_mem D.b_mem _)⟩
  apply Finite.of_surjective
    (fun i : Fin (n+1) => (QuotientGroup.mk (rep i) : D.K ⧸ (D.inside s).subgroupOf D.K))
  intro z
  induction z using QuotientGroup.induction_on with
  | _ g =>
    rcases g with ⟨g, x, rfl⟩
    obtain ⟨i, hi⟩ := (D.traverses_expand s x).2 0
    refine ⟨i, QuotientGroup.eq.mpr ?_⟩
    change ((b ^ i.val)⁻¹)⁻¹ * D.expand x ∈ D.inside s
    simpa using hi

private theorem relIndex_smul {H : Subgroup F} {g : MulAut F}
    (h : (g⁻¹ • H).IsFiniteRelIndex H) : H.IsFiniteRelIndex (g • H) := by
  have hs : (g • (g⁻¹ • H)).IsFiniteRelIndex (g • H) := h.map _
  simpa using hs

theorem of_mem_commensurator (x : Bool) :
    FreeGroup.of x ∈ Subgroup.Commensurable.commensurator D.K := by
  rw [Subgroup.Commensurable.commensurator_mem_iff]
  cases x with
  | false =>
    constructor
    · simpa [inside, axis] using D.inside_finite false
    · exact relIndex_smul (H := D.K) (g := MulAut.conj a) (D.inside_finite true)
  | true =>
    rw [Subgroup.conj_smul_eq_self_of_mem D.b_mem]

end Data
end Caprace.Schreier
