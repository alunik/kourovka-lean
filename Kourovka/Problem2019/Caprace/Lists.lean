import Caprace.Sampler
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace Caprace.ListMass
variable {α : Type*}

def mass (w : α → ℝ) (xs : List α) : ℝ := (xs.map w).prod

@[simp] theorem nil (w : α → ℝ) : mass w [] = 1 := rfl
@[simp] theorem cons (w : α → ℝ) (x : α) (xs : List α) :
    mass w (x :: xs) = w x * mass w xs := rfl

theorem nonneg {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (xs : List α) :
    0 ≤ mass w xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => exact mul_nonneg (hw x) ih

def strings (S : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | k+1 => insert [] ((S ×ˢ strings S k).image fun p => p.1 :: p.2)

theorem mem_strings {S : Finset α} {k : ℕ} {xs : List α} :
    xs ∈ strings S k ↔ xs.length ≤ k ∧ ∀ x ∈ xs, x ∈ S := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [strings]
  | succ k ih =>
    cases xs with
    | nil => simp [strings]
    | cons x xs => simp [strings, ih, and_left_comm, and_assoc, and_comm]

theorem strings_bound {w : α → ℝ} {S : Finset α}
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x ∈ S, w x ≤ 1/2) (k : ℕ) :
    ∑ xs ∈ strings S k, mass w xs ≤ 2 := by
  induction k with
  | zero => norm_num [strings]
  | succ k ih =>
    rw [strings, sum_insert (by simp), nil, sum_image (by
      rintro ⟨x,xs⟩ _ ⟨y,ys⟩ _ he
      simp at he
      simp [he])]
    rw [sum_product]
    simp only [cons, ← mul_sum, ← sum_mul]
    have hb := mul_le_mul hs ih (sum_nonneg (fun l _ => nonneg hw l)) (by norm_num)
    linarith

theorem lists_bound {w : α → ℝ} {S : Finset α}
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x ∈ S, w x ≤ 1/2)
    (L : Finset (List α)) (hL : ∀ l ∈ L, ∀ x ∈ l, x ∈ S) :
    ∑ l ∈ L, mass w l ≤ 2 := by
  refine le_trans ?_ (strings_bound hw hs (L.sup List.length))
  apply sum_le_sum_of_subset_of_nonneg
  · intro l hl
    exact mem_strings.mpr ⟨le_sup (f := List.length) hl, hL l hl⟩
  · exact fun l _ _ => nonneg hw l

def tilt (p : α → Prop) (w : α → ℝ) (q : ℝ) (x : α) : ℝ :=
  if p x then w x / q else w x

def tally (p : α → Prop) : List α → ℕ
  | [] => 0
  | x::xs => (if p x then 1 else 0) + tally p xs

theorem tilt_eq (p : α → Prop) (w : α → ℝ) {q : ℝ} (hq : 0 < q) (xs : List α) :
    mass w xs = q ^ tally p xs * mass (tilt p w q) xs := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    rw [cons, ih, cons, tally, pow_add]
    by_cases hp : p x
    · simp only [hp, tilt, ite_true, pow_one]
      field_simp
    · simp [hp, tilt, mul_left_comm]

/-- Inflation of selected letter weights bounds either the long horizontal
lists or the lists containing at least two genuine children. -/
theorem marked_bound {w : α → ℝ} {S : Finset α} {p : α → Prop} {q : ℝ} {k : ℕ}
    (hw : ∀ x, 0 ≤ w x) (hq : 0 < q) (hq' : q ≤ 1)
    (hs : ∑ x ∈ S, tilt p w q x ≤ 1/2)
    (L : Finset (List α)) (hL : ∀ l ∈ L, ∀ x ∈ l, x ∈ S)
    (hk : ∀ l ∈ L, k ≤ tally p l) :
    ∑ l ∈ L, mass w l ≤ q ^ k * 2 := by
  have hp (x : α) : 0 ≤ tilt p w q x := by
    unfold tilt
    split
    · exact div_nonneg (hw x) hq.le
    · exact hw x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lists_bound hp hs L hL)
    (pow_nonneg hq.le k))
  rw [mul_sum]
  apply sum_le_sum
  intro l hl
  rw [tilt_eq p w hq l]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le hq' (hk l hl))
    (nonneg hp l)

end Caprace.ListMass
