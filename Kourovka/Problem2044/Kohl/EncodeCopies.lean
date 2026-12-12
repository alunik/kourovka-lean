import Kohl.Basic

/-! Two integer copies of each node and a permutation swapping two disjoint images. -/
namespace Kohl.Encoding
open Tag

private def label : Tag → ℤ
  | S => 0
  | A false => 1
  | A true => 2
  | C false => 3
  | C true => 4
  | B false => 5
  | B true => 6

private def state (r : ℤ) : Tag :=
  if r = 0 then S else if r = 1 then A false else if r = 2 then A true else
  if r = 3 then C false else if r = 4 then C true else if r = 5 then B false else B true

private theorem label_bounds (t : Tag) : 0 ≤ label t ∧ label t ≤ 6 := by
  cases t with
  | S => decide
  | A e | C e | B e => cases e <;> decide

private theorem label_state {r : ℤ} (h : 0 ≤ r) (h' : r < 7) : label (state r) = r := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem state_label (t : Tag) : state (label t) = t := by
  cases t with
  | S => rfl
  | A e | C e | B e => cases e <;> rfl

def offset (c : Bool) (t : Tag) : ℤ := label t + if c then 7 else 0
def pack (c : Bool) (p : Node) : ℤ := 14 * p.2 + offset c p.1
def project (x : ℤ) : Node := (state (x % 7), x / 14)

theorem offset_bounds (c : Bool) (t : Tag) : 0 ≤ offset c t ∧ offset c t < 14 := by
  have := label_bounds t
  cases c <;> simp only [offset, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem project_pack (c : Bool) (p : Node) : project (pack c p) = p := by
  rcases p with ⟨t,x⟩
  have ht := label_bounds t
  change (state ((14 * x + offset c t) % 7), (14 * x + offset c t) / 14) = (t,x)
  apply Prod.ext
  · change state _ = t
    have hh : (14 * x + offset c t) % 7 = label t := by
      cases c <;> simp only [offset, Bool.false_eq_true, ↓reduceIte] <;> omega
    rw [hh, state_label]
  · change (14 * x + offset c t) / 14 = x
    have := offset_bounds c t
    omega

theorem pack_project (x : ℤ) : ∃ c : Bool, pack c (project x) = x := by
  have h : label (state (x % 7)) = x % 7 := label_state (by omega) (by omega)
  by_cases hx : x % 14 < 7
  · exact ⟨false, by simp only [pack, project, offset, h, Bool.false_eq_true, ↓reduceIte]; omega⟩
  · exact ⟨true, by simp only [pack, project, offset, h, ↓reduceIte]; omega⟩

theorem project_bound (x : ℤ) : (project x).2.natAbs ≤ x.natAbs + 1 := by
  change (x / 14).natAbs ≤ x.natAbs + 1
  omega

theorem disjoint_copies (x y : Node) : pack false x ≠ pack true y := by
  have hx := label_bounds x.1
  have hy := label_bounds y.1
  simp only [pack, offset, Bool.false_eq_true, ↓reduceIte]
  omega

theorem swap_images (f g : ℤ → ℤ)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hd : ∀ i j : ℤ, f i ≠ g j) :
    ∃ p : Equiv.Perm ℤ, (∀ i, p (f i) = g i) ∧ (∀ i, p (g i) = f i) ∧
      ∀ x, (∀ i, x ≠ f i) → (∀ i, x ≠ g i) → p x = x := by
  classical
  let p := fun x => if h : ∃ i, x = f i then g h.choose
    else if h : ∃ i, x = g i then f h.choose else x
  have pf (i : ℤ) : p (f i) = g i := by
    have h : ∃ j, f i = f j := ⟨i,rfl⟩
    dsimp only [p]
    rw [dite_eq_left h]
    exact congrArg g (hf h.choose_spec.symm)
  have pg (i : ℤ) : p (g i) = f i := by
    have h : ¬∃ j, g i = f j := fun ⟨j,he⟩ => hd j i he.symm
    have k : ∃ j, g i = g j := ⟨i,rfl⟩
    dsimp only [p]
    rw [dite_eq_right h, dite_eq_left k]
    exact congrArg f (hg k.choose_spec.symm)
  have po (x : ℤ) (a : ∀ i, x ≠ f i) (b : ∀ i, x ≠ g i) : p x = x := by
    have h : ¬∃ i, x = f i := fun ⟨i,he⟩ => a i he
    have k : ¬∃ i, x = g i := fun ⟨i,he⟩ => b i he
    dsimp only [p]
    rw [dite_eq_right h, dite_eq_right k]
  have pp : Function.Involutive p := by
    intro x
    by_cases h : ∃ i, x = f i
    · obtain ⟨i,rfl⟩ := h
      rw [pf, pg]
    by_cases k : ∃ i, x = g i
    · obtain ⟨i,rfl⟩ := k
      rw [pg, pf]
    have hfix := po x (fun i he => h ⟨i,he⟩) (fun i he => k ⟨i,he⟩)
    rw [hfix, hfix]
  exact ⟨⟨p,p,pp,pp⟩, pf, pg, po⟩

end Kohl.Encoding
